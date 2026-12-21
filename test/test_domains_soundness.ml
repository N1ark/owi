(* SPDX-License-Identifier: AGPL-3.0-or-later *)
(* Randomized Z3 soundness test for Ineq_domain, Known_bits_domain,
   Interval_domain, and Alpha Binder shadowing in Owi.Solver_opt. *)

module Expr = Smtml.Expr
module Value = Smtml.Value
module Ty = Smtml.Ty
module Symbol = Smtml.Symbol
module Bitvector = Smtml.Bitvector
module Binder = Smtml.Binder
module SO = Owi.Solver_opt

module Z3_mapping = Smtml.Z3_mappings.Fresh.Make ()
module Z3_solver = Smtml.Solver.Batch (Z3_mapping)

let z3 = Z3_solver.create ~logic:QF_BV ()

let z3_check (s : Expr.Set.t) =
  Z3_solver.reset z3;
  Z3_solver.check_set z3 s

let rng = Random.State.make [| 0x5073_1a21; 0xbeef_cafe; 0x2026_1221 |]

let rand_int n = Random.State.int rng n

let bv_const w (z : Z.t) = Expr.value (Value.Bitv (Bitvector.make z w))

let rand_z w =
  match rand_int 8 with
  | 0 -> Z.zero
  | 1 -> Z.one
  | 2 -> Z.minus_one
  | 3 -> Z.shift_left Z.one (w - 1)
  | 4 -> Z.pred (Z.shift_left Z.one (w - 1))
  | 5 -> Z.of_int (rand_int (min 256 (1 lsl min w 8)))
  | 6 ->
    (* sparse bitmask *)
    let b1 = rand_int w in
    let b2 = rand_int w in
    Z.logor (Z.shift_left Z.one b1) (Z.shift_left Z.one b2)
  | _ ->
    let rec build bits acc =
      if bits <= 0 then acc
      else
        let chunk = min bits 30 in
        let r = Z.of_int (Random.State.bits rng land ((1 lsl chunk) - 1)) in
        build (bits - chunk) (Z.logor (Z.shift_left acc chunk) r)
    in
    build w Z.zero

let rec gen_bv ~vars ~bool_vars w depth =
  let ty = Ty.Ty_bitv w in
  if depth <= 0 || rand_int 5 = 0 then
    if rand_int 3 = 0 then bv_const w (rand_z w)
    else Expr.symbol vars.(rand_int (Array.length vars))
  else
    let sub () = gen_bv ~vars ~bool_vars w (depth - 1) in
    match rand_int 20 with
    | 0 -> Expr.raw_unop ty Not (sub ())
    | 1 -> Expr.raw_unop ty Neg (sub ())
    | 2 -> Expr.raw_binop ty And (sub ()) (sub ())
    | 3 -> Expr.raw_binop ty Or (sub ()) (sub ())
    | 4 -> Expr.raw_binop ty Xor (sub ()) (sub ())
    | 5 -> Expr.raw_binop ty Add (sub ()) (sub ())
    | 6 -> Expr.raw_binop ty Sub (sub ()) (sub ())
    | 7 -> Expr.raw_binop ty Mul (sub ()) (sub ())
    | 8 ->
      let shift_op =
        match rand_int 6 with
        | 0 -> Ty.Binop.Shl
        | 1 -> Bvshl
        | 2 -> ShrL
        | 3 -> Bvlshr
        | 4 -> ShrA
        | _ -> Bvashr
      in
      let amt =
        if rand_int 3 < 2 then bv_const w (Z.of_int (rand_int (w + 4)))
        else sub ()
      in
      Expr.raw_binop ty shift_op (sub ()) amt
    | 9 ->
      let c = gen_cond ~vars ~bool_vars w (depth - 1) in
      Expr.raw_triop Ty_bool Ite c (sub ()) (sub ())
    | 10 ->
      let c = gen_cond ~vars ~bool_vars w (depth - 1) in
      Expr.raw_cvtop ty OfBool c
    | 11 when w >= 2 ->
      let low = rand_int w in
      let high = low + rand_int (w - low) in
      let ext_w = high - low + 1 in
      let e = Expr.raw_extract (sub ()) ~high ~low in
      if ext_w = w then e
      else if rand_int 2 = 0 then Expr.raw_cvtop ty (Zero_extend (w - ext_w)) e
      else Expr.raw_cvtop ty (Sign_extend (w - ext_w)) e
    | 12 when w >= 2 ->
      let split = 1 + rand_int (w - 1) in
      let hi = Expr.raw_extract (sub ()) ~high:(w - 1) ~low:split in
      let lo = Expr.raw_extract (sub ()) ~high:(split - 1) ~low:0 in
      Expr.raw_concat hi lo
    | 13 when w = 32 ->
      let v64 =
        Expr.raw_cvtop (Ty_bitv 64) (Zero_extend 32) (sub ())
      in
      Expr.raw_cvtop (Ty_bitv 32) WrapI64 v64
    | 14 ->
      (* masked constant pattern common in bitflags *)
      Expr.raw_binop ty And (sub ()) (bv_const w (rand_z w))
    | 15 ->
      Expr.raw_binop ty Or (sub ()) (bv_const w (rand_z w))
    | 16 ->
      Expr.raw_binop ty Xor (sub ()) (bv_const w (rand_z w))
    | 17 ->
      Expr.raw_binop ty Add (sub ()) (bv_const w (rand_z w))
    | 18 ->
      Expr.raw_binop ty Mul (sub ()) (bv_const w (Z.of_int (1 + rand_int 16)))
    | _ -> Expr.symbol vars.(rand_int (Array.length vars))

and gen_atom ~vars ~bool_vars w depth =
  let ty = Ty.Ty_bitv w in
  match rand_int 12 with
  | 0 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    let b = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_relop ty Eq a b
  | 1 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    let b = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_relop ty Ne a b
  | 2 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    let b = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_relop ty LtU a b
  | 3 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    let b = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_relop ty LeU a b
  | 4 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    let b = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_relop ty Lt a b
  | 5 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    let b = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_relop ty Le a b
  | 6 ->
    let a = gen_bv ~vars ~bool_vars w depth in
    Expr.raw_cvtop ty ToBool a
  | 7 ->
    let k = 2 + rand_int 4 in
    let es = List.init k (fun _ -> gen_bv ~vars ~bool_vars w (max 0 (depth - 1))) in
    Expr.raw_naryop Ty_bool Distinct es
  | 8 ->
    (* Variable equality/mask constraint to trigger backward propagation *)
    let v = Expr.symbol vars.(rand_int (Array.length vars)) in
    let mask_c = bv_const w (rand_z w) in
    let rhs = bv_const w (rand_z w) in
    Expr.raw_relop ty Eq (Expr.raw_binop ty And v mask_c) rhs
  | 9 ->
    let v = Expr.symbol vars.(rand_int (Array.length vars)) in
    let rhs = bv_const w (rand_z w) in
    let op =
      match rand_int 6 with
      | 0 -> Ty.Relop.Eq
      | 1 -> Ne
      | 2 -> LtU
      | 3 -> LeU
      | 4 -> Lt
      | _ -> Le
    in
    Expr.raw_relop ty op v rhs
  | 10 ->
    let b1 = Expr.symbol bool_vars.(rand_int (Array.length bool_vars)) in
    let b2 = Expr.symbol bool_vars.(rand_int (Array.length bool_vars)) in
    if rand_int 2 = 0 then Expr.raw_relop Ty_bool Ne b1 b2
    else Expr.raw_relop Ty_bool Eq b1 b2
  | _ ->
    let v1 = Expr.symbol vars.(rand_int (Array.length vars)) in
    let v2 = Expr.symbol vars.(rand_int (Array.length vars)) in
    if rand_int 2 = 0 then Expr.raw_relop ty Ne v1 v2
    else Expr.raw_relop ty Eq v1 v2

and gen_cond ~vars ~bool_vars w depth =
  if depth <= 0 then gen_atom ~vars ~bool_vars w 0
  else
    match rand_int 5 with
    | 0 -> Expr.raw_unop Ty_bool Not (gen_atom ~vars ~bool_vars w (depth - 1))
    | 1 ->
      Expr.raw_binop Ty_bool And
        (gen_atom ~vars ~bool_vars w (depth - 1))
        (gen_atom ~vars ~bool_vars w (depth - 1))
    | 2 ->
      Expr.raw_binop Ty_bool Or
        (gen_atom ~vars ~bool_vars w (depth - 1))
        (gen_atom ~vars ~bool_vars w (depth - 1))
    | _ -> gen_atom ~vars ~bool_vars w (depth - 1)

type counters =
  { mutable sat : int
  ; mutable unsat : int
  ; mutable simplified : int
  ; mutable unknown : int
  ; mutable errors : int
  }

let mk_counters () = { sat = 0; unsat = 0; simplified = 0; unknown = 0; errors = 0 }

let verify_domain ~name ~counters ~pc ~cond ~z3_pc ~z3_both res =
  match res with
  | `Unsat ->
    counters.unsat <- counters.unsat + 1;
    if z3_both = `Sat then begin
      counters.errors <- counters.errors + 1;
      Fmt.epr "SOUNDNESS ERROR [%s]: claimed Unsat but Z3 says Sat!@." name;
      Fmt.epr "  PC: %a@." Expr.Set.pp pc;
      Fmt.epr "  Cond: %a@." Expr.pp cond
    end
  | `Sat ->
    counters.sat <- counters.sat + 1;
    if z3_pc = `Sat then begin
      let neg_cond = Expr.raw_unop Ty_bool Not cond in
      let z3_neg = z3_check (Expr.Set.add neg_cond pc) in
      if z3_both = `Unsat || z3_neg = `Sat then begin
        counters.errors <- counters.errors + 1;
        Fmt.epr
          "SOUNDNESS ERROR [%s]: claimed Sat (pc|=cond) under SAT PC, but Z3 \
           disagrees!@."
          name;
        Fmt.epr "  PC: %a@." Expr.Set.pp pc;
        Fmt.epr "  Cond: %a@." Expr.pp cond
      end
    end
  | `Simplified cond' ->
    counters.simplified <- counters.simplified + 1;
    if not (Expr.equal cond cond') then begin
      let diff = Expr.raw_relop Ty_bool Ne cond cond' in
      let z3_diff = z3_check (Expr.Set.add diff pc) in
      if z3_diff = `Sat then begin
        counters.errors <- counters.errors + 1;
        Fmt.epr
          "SOUNDNESS ERROR [%s]: simplified cond not equivalent under PC!@."
          name;
        Fmt.epr "  PC: %a@." Expr.Set.pp pc;
        Fmt.epr "  Cond: %a@." Expr.pp cond;
        Fmt.epr "  Cond': %a@." Expr.pp cond'
      end
    end
  | `Unknown -> counters.unknown <- counters.unknown + 1

let run_suite ~width ~trials ~iv_c ~ineq_c ~kb_c =
  let vars =
    Array.init 4 (fun i -> Symbol.make_const (Ty.Ty_bitv width) (Fmt.str "x%d" i))
  in
  let bool_vars =
    Array.init 3 (fun i -> Symbol.make_const Ty.Ty_bool (Fmt.str "b%d" i))
  in
  for _ = 1 to trials do
    let n_pc = 1 + rand_int 5 in
    let pc =
      let rec loop k acc =
        if k <= 0 then acc
        else
          let fact = gen_cond ~vars ~bool_vars width (1 + rand_int 2) in
          loop (k - 1) (Expr.Set.add fact acc)
      in
      loop n_pc Expr.Set.empty
    in
    let cond = gen_cond ~vars ~bool_vars width (1 + rand_int 2) in
    let z3_pc = z3_check pc in
    let z3_both = z3_check (Expr.Set.add cond pc) in
    (* 1. Interval_domain *)
    let iv_res =
      match SO.Interval_domain.check pc cond with
      | `Sat -> `Sat
      | `Unsat -> `Unsat
      | `Unknown _ -> `Unknown
    in
    verify_domain ~name:(Fmt.str "Interval/BV%d" width) ~counters:iv_c ~pc ~cond
      ~z3_pc ~z3_both iv_res;
    (* 2. Ineq_domain *)
    let ineq_res =
      match SO.Ineq_domain.check pc cond with
      | `Sat -> `Sat
      | `Unsat -> `Unsat
      | `Unknown -> `Unknown
    in
    verify_domain ~name:(Fmt.str "Ineq/BV%d" width) ~counters:ineq_c ~pc ~cond
      ~z3_pc ~z3_both ineq_res;
    (* 3. Known_bits_domain *)
    let kb_res = SO.Known_bits_domain.check pc cond in
    verify_domain ~name:(Fmt.str "Known_bits/BV%d" width) ~counters:kb_c ~pc
      ~cond ~z3_pc ~z3_both kb_res
  done

let test_bv1_ofbool_regression ~iv_c ~kb_c =
  (* Explicit regression test for O-5: OfBool at w=1 has signed range [-1, 0],
     NOT [0, 1]! So OfBool(b) <_s 0 MUST be satisfiable (when b=true -> 1_1 = -1_s)! *)
  let b = Expr.symbol (Symbol.make_const Ty.Ty_bool "b") in
  let ob = Expr.raw_cvtop (Ty.Ty_bitv 1) OfBool b in
  let z0 = bv_const 1 Z.zero in
  let cond_lt0 = Expr.raw_relop (Ty.Ty_bitv 1) Lt ob z0 in
  let cond_gt0 = Expr.raw_relop (Ty.Ty_bitv 1) Lt z0 ob in
  let pc = Expr.Set.empty in
  let check_one cond =
    let z3_pc = z3_check pc in
    let z3_both = z3_check (Expr.Set.add cond pc) in
    let iv_res =
      match SO.Interval_domain.check pc cond with
      | `Sat -> `Sat
      | `Unsat -> `Unsat
      | `Unknown _ -> `Unknown
    in
    verify_domain ~name:"Interval/BV1-OfBool" ~counters:iv_c ~pc ~cond ~z3_pc
      ~z3_both iv_res;
    let kb_res = SO.Known_bits_domain.check pc cond in
    verify_domain ~name:"Known_bits/BV1-OfBool" ~counters:kb_c ~pc ~cond ~z3_pc
      ~z3_both kb_res
  in
  check_one cond_lt0;
  check_one cond_gt0;
  (* Also check that Interval_domain does NOT falsely return Unsat on OfBool(b) <_s 0 *)
  assert (
    match SO.Interval_domain.check pc cond_lt0 with `Unsat -> false | _ -> true );
  (* And DOES prove OfBool(b) >_s 0 is Unsat (signed 1-bit max is 0)! *)
  assert (
    match SO.Interval_domain.check pc cond_gt0 with `Unsat -> true | _ -> false )

let test_alpha_binder_shadowing () =
  (* Explicit regression test for O-5: Binder shadowing a free variable x must
     NOT conflate bound x with free x! *)
  let x = Symbol.make_const (Ty.Ty_bitv 32) "x" in
  let y = Symbol.make_const (Ty.Ty_bitv 32) "y" in
  let ex = Expr.symbol x in
  let ey = Expr.symbol y in
  let z0 = bv_const 32 Z.zero in
  (* Query 1: free x = 0 /\ forall x. x = x  (bound x shadows free x) *)
  let f1 =
    Expr.Set.of_list
      [ Expr.raw_relop (Ty.Ty_bitv 32) Eq ex z0
      ; Expr.binder Binder.Forall [ ex ] (Expr.raw_relop (Ty.Ty_bitv 32) Eq ex ex)
      ]
  in
  (* Query 2: free x = 0 /\ forall y. y = y  (alpha-equivalent to Query 1!) *)
  let f2 =
    Expr.Set.of_list
      [ Expr.raw_relop (Ty.Ty_bitv 32) Eq ex z0
      ; Expr.binder Binder.Forall [ ey ] (Expr.raw_relop (Ty.Ty_bitv 32) Eq ey ey)
      ]
  in
  (* Query 3: free x = 0 /\ forall y. x = y  (NOT alpha-equivalent to Query 1!) *)
  let f3 =
    Expr.Set.of_list
      [ Expr.raw_relop (Ty.Ty_bitv 32) Eq ex z0
      ; Expr.binder Binder.Forall [ ey ] (Expr.raw_relop (Ty.Ty_bitv 32) Eq ex ey)
      ]
  in
  let c1 = SO.Alpha.canonicalize_set f1 in
  let c2 = SO.Alpha.canonicalize_set f2 in
  let c3 = SO.Alpha.canonicalize_set f3 in
  assert (Expr.Set.equal c1 c2);
  assert (not (Expr.Set.equal c1 c3))

let () =
  let iv_c = mk_counters () in
  let ineq_c = mk_counters () in
  let kb_c = mk_counters () in
  test_bv1_ofbool_regression ~iv_c ~kb_c;
  test_alpha_binder_shadowing ();
  run_suite ~width:8 ~trials:400 ~iv_c ~ineq_c ~kb_c;
  run_suite ~width:32 ~trials:400 ~iv_c ~ineq_c ~kb_c;
  run_suite ~width:64 ~trials:300 ~iv_c ~ineq_c ~kb_c;
  let total_trials = 2 + 400 + 400 + 300 in
  let total_errors = iv_c.errors + ineq_c.errors + kb_c.errors in
  Fmt.pr
    "=== Domain Soundness Summary (%d trials across BV1/BV8/BV32/BV64) ===@."
    total_trials;
  Fmt.pr "  Interval_domain  : sat=%d unsat=%d unknown=%d errors=%d@."
    iv_c.sat iv_c.unsat iv_c.unknown iv_c.errors;
  Fmt.pr "  Ineq_domain      : sat=%d unsat=%d unknown=%d errors=%d@."
    ineq_c.sat ineq_c.unsat ineq_c.unknown ineq_c.errors;
  Fmt.pr
    "  Known_bits_domain: sat=%d unsat=%d simplified=%d errors=%d@."
    kb_c.sat kb_c.unsat kb_c.simplified kb_c.errors;
  Fmt.pr "  Alpha Binder shadowing test: PASS@.";
  if total_errors > 0 then begin
    Fmt.epr "FAILED with %d soundness errors!@." total_errors;
    exit 1
  end
  else Fmt.pr "ALL %d TRIALS PASSED WITH 0 SOUNDNESS ERRORS!@." total_trials

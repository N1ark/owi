(* SPDX-License-Identifier: AGPL-3.0-or-later *)
(* Soteria-style solver-layer optimizations & funnel instrumentation for Owi. *)

module Expr = Smtml.Expr
module Value = Smtml.Value
module Ty = Smtml.Ty
module Symbol = Smtml.Symbol
module Bitvector = Smtml.Bitvector
module Binder = Smtml.Binder
module Eval = Smtml.Eval
module Cache = Smtml.Cache

module Config = struct
  let env_flag_opt name =
    match Unix.getenv name with
    | exception Not_found -> None
    | "1" | "true" | "TRUE" | "yes" -> Some true
    | "0" | "false" | "FALSE" | "no" | "" -> Some false
    | _ -> None

  let env_flag ?(default = false) name =
    match env_flag_opt name with Some b -> b | None -> default

  let opt_raw = env_flag "OWI_OPT_RAW"

  let opt_full = (not opt_raw) && env_flag "OWI_OPT_FULL"

  let opt_no_cache = env_flag ~default:opt_raw "OWI_OPT_NO_CACHE"

  let opt_cache_explicit_off =
    match env_flag_opt "OWI_OPT_CACHE" with Some false -> true | _ -> false

  (* Only use stock Owi's 64-entry Cache.Strong + neg_unsat in Stock mode
     (opt_full = false, opt_raw = false, opt_no_cache = false,
     opt_no_stock_cache = false, OWI_OPT_CACHE not explicitly 0). *)
  let opt_no_stock_cache =
    env_flag
      ~default:(opt_raw || opt_full || opt_no_cache || opt_cache_explicit_off)
      "OWI_OPT_NO_STOCK_CACHE"

  let opt_cache =
    (not opt_raw) && (not opt_no_cache)
    && env_flag ~default:opt_full "OWI_OPT_CACHE"

  let opt_alpha_cache =
    (not opt_raw) && (not opt_no_cache)
    && env_flag ~default:opt_full "OWI_OPT_ALPHA_CACHE"

  let opt_eq = (not opt_raw) && env_flag ~default:opt_full "OWI_OPT_EQ"

  let opt_ineq = (not opt_raw) && env_flag ~default:false "OWI_OPT_INEQ"

  let opt_interval =
    (not opt_raw) && env_flag ~default:opt_full "OWI_OPT_INTERVAL"

  let opt_known_bits =
    (not opt_raw) && env_flag ~default:false "OWI_OPT_KNOWN_BITS"

  let opt_ctx_simp =
    (not opt_raw) && env_flag ~default:opt_full "OWI_OPT_CTX_SIMP"

  let opt_trivial =
    (not opt_raw) && env_flag ~default:opt_full "OWI_OPT_TRIVIAL"

  let opt_cex_cache =
    (not opt_raw) && env_flag ~default:opt_full "OWI_OPT_CEX_CACHE"

  let opt_reset = env_flag "OWI_OPT_RESET"

  let stats_file =
    match Unix.getenv "OWI_STATS_FILE" with
    | exception Not_found -> None
    | "" -> None
    | s -> Some s
end

module Stats = struct
  let select_calls = Atomic.make 0

  let trivially_resolved = Atomic.make 0

  let check_sat_calls = Atomic.make 0

  let ctx_simp_resolved = Atomic.make 0

  let eq_resolved = Atomic.make 0

  let ineq_resolved = Atomic.make 0

  let interval_resolved = Atomic.make 0

  let known_bits_resolved = Atomic.make 0

  let exact_cache_hits = Atomic.make 0

  let alpha_cache_hits = Atomic.make 0

  let neg_unsat_hits = Atomic.make 0

  let cex_cache_hits = Atomic.make 0

  let trivial_model_sat = Atomic.make 0

  let smt_check_calls = Atomic.make 0

  let smt_model_calls = Atomic.make 0

  let smt_time_ns = Atomic.make 0L

  let wall_counter : Mtime_clock.counter ref = ref (Mtime_clock.counter ())

  let path_count_ref : int Atomic.t option ref = ref None

  let on_interrupt : (unit -> unit) ref = ref (fun () -> ())

  let dumped_final = Atomic.make false

  let at_exit_installed = Atomic.make false

  let tmp_seq = Atomic.make 0

  let last_flush_ns = Atomic.make 0L

  let periodic_counter = Atomic.make 0

  let active_smt = Atomic.make 0

  let active_smt_start_ns = Atomic.make 0L

  let flush_interval_ns = 250_000_000L

  let flush_query_stride = 256

  let[@inline] incr r = Atomic.incr r

  let add_smt_ns ns =
    let rec loop () =
      let old = Atomic.get smt_time_ns in
      if Atomic.compare_and_set smt_time_ns old (Prelude.Int64.add old ns) then ()
      else loop ()
    in
    loop ()

  let time_smt f =
    let c = Mtime_clock.counter () in
    let now_ns = Mtime.Span.to_uint64_ns (Mtime_clock.count !wall_counter) in
    Atomic.incr active_smt;
    Atomic.set active_smt_start_ns now_ns;
    Fun.protect f ~finally:(fun () ->
      Atomic.decr active_smt;
      Atomic.set active_smt_start_ns 0L;
      let span = Mtime_clock.count c in
      add_smt_ns (Mtime.Span.to_uint64_ns span) )

  let write_atomic ~total_time_s ~path_count ~include_inflight_smt =
    match Config.stats_file with
    | None -> ()
    | Some path ->
      let ctx_simp = Atomic.get ctx_simp_resolved in
      let eq = Atomic.get eq_resolved in
      let ineq = Atomic.get ineq_resolved in
      let iv = Atomic.get interval_resolved in
      let kb = Atomic.get known_bits_resolved in
      let ctx_resolved = ctx_simp + eq + ineq + iv + kb in
      let exact = Atomic.get exact_cache_hits in
      let alpha = Atomic.get alpha_cache_hits in
      let neg_u = Atomic.get neg_unsat_hits in
      let cache_hits = exact + alpha + neg_u in
      let smt_chk = Atomic.get smt_check_calls in
      let smt_mod = Atomic.get smt_model_calls in
      let smt_calls = smt_chk + smt_mod in
      let base_smt_ns = Atomic.get smt_time_ns in
      let smt_ns =
        if include_inflight_smt && Atomic.get active_smt = 1 then
          let start_ns = Atomic.get active_smt_start_ns in
          let now_ns =
            Mtime.Span.to_uint64_ns (Mtime_clock.count !wall_counter)
          in
          if
            Prelude.Int64.compare start_ns 0L > 0
            && Prelude.Int64.compare now_ns start_ns > 0
          then
            Prelude.Int64.add base_smt_ns (Prelude.Int64.sub now_ns start_ns)
          else base_smt_ns
        else base_smt_ns
      in
      let smt_time_s = Prelude.Int64.to_float smt_ns /. 1_000_000_000.0 in
      let json =
        `Assoc
          [ ("select_calls", `Int (Atomic.get select_calls))
          ; ("check_sat_calls", `Int (Atomic.get check_sat_calls))
          ; ("trivially_resolved", `Int (Atomic.get trivially_resolved))
          ; ("ctx_resolved", `Int ctx_resolved)
          ; ("ctx_simp_resolved", `Int ctx_simp)
          ; ("eq_resolved", `Int eq)
          ; ("ineq_resolved", `Int ineq)
          ; ("interval_resolved", `Int iv)
          ; ("known_bits_resolved", `Int kb)
          ; ("trivial_model_sat", `Int (Atomic.get trivial_model_sat))
          ; ("cex_cache_hits", `Int (Atomic.get cex_cache_hits))
          ; ("cache_hits", `Int cache_hits)
          ; ("exact_cache_hits", `Int exact)
          ; ("alpha_cache_hits", `Int alpha)
          ; ("neg_unsat_hits", `Int neg_u)
          ; ("smt_calls", `Int smt_calls)
          ; ("smt_check_calls", `Int smt_chk)
          ; ("smt_model_calls", `Int smt_mod)
          ; ("smt_time_s", `Float smt_time_s)
          ; ("total_time_s", `Float total_time_s)
          ; ("path_count", `Int path_count)
          ]
      in
      let seq = Atomic.fetch_and_add tmp_seq 1 in
      let tmp = Fmt.str "%s.tmp.%d.%d" path (Unix.getpid ()) seq in
      let payload = Yojson.Basic.to_string json in
      Out_channel.with_open_bin tmp (fun oc ->
        Out_channel.output_string oc payload;
        Out_channel.flush oc );
      Unix.rename tmp path

  let dump ~total_time_s ~path_count =
    write_atomic ~total_time_s ~path_count ~include_inflight_smt:false;
    Atomic.set dumped_final true

  let dump_current () =
    match Config.stats_file with
    | None -> ()
    | Some _ ->
      let total_time_s =
        Prelude.Int64.to_float
          (Mtime.Span.to_uint64_ns (Mtime_clock.count !wall_counter))
        /. 1_000_000_000.0
      in
      let path_count =
        match !path_count_ref with Some r -> Atomic.get r | None -> 0
      in
      ( try write_atomic ~total_time_s ~path_count ~include_inflight_smt:true
        with _ -> () )

  let maybe_periodic_flush ?(force_check_time = false) () =
    match Config.stats_file with
    | None -> ()
    | Some _ ->
      let n = Atomic.fetch_and_add periodic_counter 1 in
      if force_check_time || n land (flush_query_stride - 1) = 0 then begin
        let now_ns =
          Mtime.Span.to_uint64_ns (Mtime_clock.count !wall_counter)
        in
        let prev = Atomic.get last_flush_ns in
        if
          Prelude.Int64.compare (Prelude.Int64.sub now_ns prev) flush_interval_ns
          >= 0
        then
          if Atomic.compare_and_set last_flush_ns prev now_ns then
            dump_current ()
      end

  let init ~wall_counter:wc ~path_count ~on_interrupt:oi =
    wall_counter := wc;
    path_count_ref := Some path_count;
    on_interrupt := oi;
    Atomic.set dumped_final false;
    Atomic.set last_flush_ns 0L;
    match Config.stats_file with
    | None -> ()
    | Some _ ->
      let handle exit_code _sig =
        (try !on_interrupt () with _ -> ());
        dump_current ();
        Atomic.set dumped_final true;
        exit exit_code
      in
      Sys.set_signal Sys.sigterm (Sys.Signal_handle (handle 143));
      Sys.set_signal Sys.sigint (Sys.Signal_handle (handle 130));
      if Atomic.compare_and_set at_exit_installed false true then
        at_exit (fun () ->
          if not (Atomic.get dumped_final) then dump_current () )
end

(* -------------------------------------------------------------------------- *)
(* Common helpers                                                             *)
(* -------------------------------------------------------------------------- *)

let rec flatten_and (e : Expr.t) (acc : Expr.t list) : Expr.t list =
  match Expr.view e with
  | Binop (Ty_bool, And, a, b) -> flatten_and a (flatten_and b acc)
  | Naryop (Ty_bool, Logand, es) ->
    List.fold_left (fun acc x -> flatten_and x acc) acc es
  | Val True -> acc
  | _ -> e :: acc

let flatten_set (pc : Expr.Set.t) : Expr.t list =
  Expr.Set.fold (fun e acc -> flatten_and e acc) pc []

let expr_true = Expr.value Value.True

let expr_false = Expr.value Value.False

let[@inline] negate_bool (e : Expr.t) : Expr.t = Expr.unop Ty.Ty_bool Not e

let[@inline] expr_and (a : Expr.t) (b : Expr.t) : Expr.t =
  Expr.binop Ty.Ty_bool And a b

let[@inline] expr_or (a : Expr.t) (b : Expr.t) : Expr.t =
  Expr.binop Ty.Ty_bool Or a b

let[@inline] is_non_fp_expr (e : Expr.t) : bool =
  match Expr.return_type e with Ty.Ty_fp _ | Ty.Ty_real -> false | _ -> true

(* -------------------------------------------------------------------------- *)
(* S9: Contextual Simplification under PC                                     *)
(* -------------------------------------------------------------------------- *)

module Ctx_simp = struct
  let check (pc : Expr.Set.t) (cond : Expr.t) :
    [ `Sat | `Unsat | `Simplified of Expr.t ] =
    let facts_list = flatten_set pc in
    let facts =
      List.fold_left (fun s e -> Expr.Set.add e s) Expr.Set.empty facts_list
    in
    let neg_facts =
      List.fold_left
        (fun s e ->
          match Expr.return_type e with
          | Ty.Ty_bool -> Expr.Set.add (negate_bool e) s
          | _ -> s )
        Expr.Set.empty facts_list
    in
    let is_known_true e = Expr.Set.mem e facts in
    let is_known_false e = Expr.Set.mem e neg_facts in
    if is_known_true cond then `Sat
    else if is_known_false cond then `Unsat
    else if Expr.Set.mem (negate_bool cond) facts then `Unsat
    else
      let memo : (int, Expr.t) Hashtbl.t = Hashtbl.create 64 in
      let rec rewrite (e : Expr.t) : Expr.t =
        let h = Expr.hash e in
        match Hashtbl.find_opt memo h with
        | Some r -> r
        | None ->
          let r =
            if is_known_true e then expr_true
            else if is_known_false e then expr_false
            else
              match Expr.view e with
              | Val _ | Symbol _ | Ptr _ | Binder _ | List _ | App _ -> e
              | Unop (Ty_bool, Not, a) ->
                let a' = rewrite a in
                if Expr.equal a a' then e else negate_bool a'
              | Unop (ty, op, a) ->
                let a' = rewrite a in
                if Expr.equal a a' then e else Expr.unop ty op a'
              | Binop (Ty_bool, And, a, b) -> (
                let a' = rewrite a in
                match Expr.view a' with
                | Val False -> expr_false
                | Val True -> rewrite b
                | _ ->
                  let b' = rewrite b in
                  if Expr.equal a a' && Expr.equal b b' then e
                  else expr_and a' b' )
              | Binop (Ty_bool, Or, a, b) -> (
                let a' = rewrite a in
                match Expr.view a' with
                | Val True -> expr_true
                | Val False -> rewrite b
                | _ ->
                  let b' = rewrite b in
                  if Expr.equal a a' && Expr.equal b b' then e
                  else expr_or a' b' )
              | Binop (ty, op, a, b) ->
                let a' = rewrite a in
                let b' = rewrite b in
                if Expr.equal a a' && Expr.equal b b' then e
                else Expr.binop ty op a' b'
              | Triop (ty, Ite, c, t, f) -> (
                let c' = rewrite c in
                match Expr.view c' with
                | Val True -> rewrite t
                | Val False -> rewrite f
                | _ ->
                  let t' = rewrite t in
                  let f' = rewrite f in
                  if Expr.equal c c' && Expr.equal t t' && Expr.equal f f' then e
                  else Expr.triop ty Ite c' t' f' )
              | Triop (ty, op, a, b, c) ->
                let a' = rewrite a in
                let b' = rewrite b in
                let c' = rewrite c in
                if Expr.equal a a' && Expr.equal b b' && Expr.equal c c' then e
                else Expr.triop ty op a' b' c'
              | Relop (ty, op, a, b) ->
                let a' = rewrite a in
                let b' = rewrite b in
                if Expr.equal a a' && Expr.equal b b' then e
                else Expr.relop ty op a' b'
              | Cvtop (ty, op, a) ->
                let a' = rewrite a in
                if Expr.equal a a' then e else Expr.cvtop ty op a'
              | Naryop (ty, op, es) ->
                let es' = List.map rewrite es in
                if List.equal Expr.equal es es' then e else Expr.naryop ty op es'
              | Extract (a, high, low) ->
                let a' = rewrite a in
                if Expr.equal a a' then e else Expr.extract a' ~high ~low
              | Concat (a, b) ->
                let a' = rewrite a in
                let b' = rewrite b in
                if Expr.equal a a' && Expr.equal b b' then e
                else Expr.concat a' b'
          in
          Hashtbl.replace memo h r;
          r
      in
      let cond' = rewrite cond in
      match Expr.view cond' with
      | Val True -> `Sat
      | Val False -> `Unsat
      | _ ->
        if is_known_true cond' then `Sat
        else if is_known_false cond' then `Unsat
        else `Simplified cond'
end

(* -------------------------------------------------------------------------- *)
(* S4b: Equality Union-Find & Substitution Domain                             *)
(* -------------------------------------------------------------------------- *)

module Eq_domain = struct
  type uf =
    { parent : (int, int) Hashtbl.t
    ; rep : (int, Expr.t) Hashtbl.t
    ; neqs : (int * int) list ref
    ; mutable unsat : bool
    }

  let create () =
    { parent = Hashtbl.create 64
    ; rep = Hashtbl.create 64
    ; neqs = ref []
    ; unsat = false
    }

  let[@inline] is_val (e : Expr.t) =
    match Expr.view e with Val _ -> true | _ -> false

  let[@inline] is_sym (e : Expr.t) =
    match Expr.view e with Symbol _ -> true | _ -> false

  let rank_expr (e : Expr.t) =
    if is_val e then 0 else if is_sym e then 1 else 2

  let rec find_id uf id =
    match Hashtbl.find_opt uf.parent id with
    | None -> id
    | Some p ->
      if p = id then id
      else
        let r = find_id uf p in
        Hashtbl.replace uf.parent id r;
        r

  let ensure uf (e : Expr.t) =
    let id = Expr.hash e in
    if not (Hashtbl.mem uf.rep id) then begin
      Hashtbl.replace uf.parent id id;
      Hashtbl.replace uf.rep id e
    end;
    find_id uf id

  let find uf (e : Expr.t) : Expr.t =
    let id = Expr.hash e in
    if not (Hashtbl.mem uf.rep id) then e
    else
      let r = find_id uf id in
      match Hashtbl.find_opt uf.rep r with Some e' -> e' | None -> e

  let union uf (a : Expr.t) (b : Expr.t) =
    if not (is_non_fp_expr a && is_non_fp_expr b) then ()
    else
      let ra = ensure uf a in
      let rb = ensure uf b in
      if ra = rb then ()
      else
        let ea =
          match Hashtbl.find_opt uf.rep ra with
          | Some e -> e
          | None -> assert false
        in
        let eb =
          match Hashtbl.find_opt uf.rep rb with
          | Some e -> e
          | None -> assert false
        in
        match (Expr.view ea, Expr.view eb) with
        | Val v1, Val v2 ->
          if not (Value.equal v1 v2) then uf.unsat <- true
        | _ ->
          let keep_a =
            let r1 = rank_expr ea and r2 = rank_expr eb in
            if r1 <> r2 then r1 < r2 else ra < rb
          in
          if keep_a then Hashtbl.replace uf.parent rb ra
          else Hashtbl.replace uf.parent ra rb

  let add_neq uf a b =
    if is_non_fp_expr a && is_non_fp_expr b then
      let ra = ensure uf a in
      let rb = ensure uf b in
      if ra = rb then uf.unsat <- true else uf.neqs := (ra, rb) :: !(uf.neqs)

  let add_fact uf (e : Expr.t) =
    match Expr.view e with
    | Val False -> uf.unsat <- true
    | Relop (_, Eq, a, b) -> union uf a b
    | Relop (_, Ne, a, b) -> add_neq uf a b
    | Unop (Ty_bool, Not, inner) -> (
      match Expr.view inner with
      | Relop (_, Eq, a, b) -> add_neq uf a b
      | Relop (_, Ne, a, b) -> union uf a b
      | Symbol _ -> union uf inner expr_false
      | _ -> () )
    | Symbol _ -> union uf e expr_true
    | _ -> ()

  let check_neqs uf =
    if uf.unsat then true
    else
      List.exists
        (fun (a, b) -> find_id uf a = find_id uf b)
        !(uf.neqs)

  let has_neq uf a b =
    let ra = find_id uf (Expr.hash a) in
    let rb = find_id uf (Expr.hash b) in
    List.exists
      (fun (x, y) ->
        let rx = find_id uf x and ry = find_id uf y in
        (rx = ra && ry = rb) || (rx = rb && ry = ra) )
      !(uf.neqs)

  let subst_expr uf (e : Expr.t) : Expr.t =
    let memo : (int, Expr.t) Hashtbl.t = Hashtbl.create 64 in
    let rec go (e : Expr.t) : Expr.t =
      let h = Expr.hash e in
      match Hashtbl.find_opt memo h with
      | Some r -> r
      | None ->
        let rep = find uf e in
        let r =
          if (not (Expr.equal rep e)) && rank_expr rep <= 1 then rep
          else
            match Expr.view e with
            | Val _ | Symbol _ | Ptr _ | Binder _ | List _ | App _ -> rep
            | Unop (ty, op, a) ->
              let a' = go a in
              if Expr.equal a a' then e else Expr.unop ty op a'
            | Binop (ty, op, a, b) ->
              let a' = go a and b' = go b in
              if Expr.equal a a' && Expr.equal b b' then e
              else Expr.binop ty op a' b'
            | Triop (ty, op, a, b, c) ->
              let a' = go a and b' = go b and c' = go c in
              if Expr.equal a a' && Expr.equal b b' && Expr.equal c c' then e
              else Expr.triop ty op a' b' c'
            | Relop (ty, op, a, b) ->
              let a' = go a and b' = go b in
              if Expr.equal a a' && Expr.equal b b' then e
              else Expr.relop ty op a' b'
            | Cvtop (ty, op, a) ->
              let a' = go a in
              if Expr.equal a a' then e else Expr.cvtop ty op a'
            | Naryop (ty, op, es) ->
              let es' = List.map go es in
              if List.equal Expr.equal es es' then e else Expr.naryop ty op es'
            | Extract (a, high, low) ->
              let a' = go a in
              if Expr.equal a a' then e else Expr.extract a' ~high ~low
            | Concat (a, b) ->
              let a' = go a and b' = go b in
              if Expr.equal a a' && Expr.equal b b' then e
              else Expr.concat a' b'
        in
        Hashtbl.replace memo h r;
        r
    in
    go e

  let check (pc : Expr.Set.t) (cond : Expr.t) :
    [ `Sat | `Unsat | `Simplified of Expr.t ] =
    let uf = create () in
    List.iter (add_fact uf) (flatten_set pc);
    if check_neqs uf then `Unsat
    else
      let direct =
        match Expr.view cond with
        | Relop (_, Eq, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          let fa = find uf a and fb = find uf b in
          if Expr.equal fa fb then Some `Sat
          else
            ( match (Expr.view fa, Expr.view fb) with
            | Val v1, Val v2 ->
              Some (if Value.equal v1 v2 then `Sat else `Unsat)
            | _ -> if has_neq uf a b then Some `Unsat else None )
        | Relop (_, Ne, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          let fa = find uf a and fb = find uf b in
          if Expr.equal fa fb then Some `Unsat
          else
            ( match (Expr.view fa, Expr.view fb) with
            | Val v1, Val v2 ->
              Some (if Value.equal v1 v2 then `Unsat else `Sat)
            | _ -> if has_neq uf a b then Some `Sat else None )
        | _ -> None
      in
      match direct with
      | Some res -> res
      | None -> (
        let cond' = subst_expr uf cond in
        match Expr.view cond' with
        | Val True -> `Sat
        | Val False -> `Unsat
        | _ ->
          (* Also check if adding cond' conjuncts directly contradicts uf *)
          List.iter (add_fact uf) (flatten_and cond' []);
          if check_neqs uf then `Unsat else `Simplified cond' )
end

(* -------------------------------------------------------------------------- *)
(* S4a: Sound Fixed-Width BV Interval + Disequality-Hole Domain               *)
(* -------------------------------------------------------------------------- *)

module Interval_domain = struct
  type iv =
    { w : int
    ; u_lo : Z.t
    ; u_hi : Z.t
    ; s_lo : Z.t
    ; s_hi : Z.t
    ; neq : Z.t list (* excluded unsigned values, capped at 16 *)
    }

  let pow2_cache : Z.t array = Array.init 130 (fun n -> Z.shift_left Z.one n)

  let[@inline] pow2 n =
    if n >= 0 && n < 130 then Array.unsafe_get pow2_cache n
    else Z.shift_left Z.one n

  let[@inline] full_of w = pow2 w

  let[@inline] half_of w = pow2 (w - 1)

  let[@inline] u_max w = Z.pred (full_of w)

  let[@inline] s_min w = Z.neg (half_of w)

  let[@inline] s_max w = Z.pred (half_of w)

  let[@inline] to_unsigned w z = Z.logand z (u_max w)

  let[@inline] to_signed w u =
    if Z.geq u (half_of w) then Z.sub u (full_of w) else u

  let top w =
    { w
    ; u_lo = Z.zero
    ; u_hi = u_max w
    ; s_lo = s_min w
    ; s_hi = s_max w
    ; neq = []
    }

  let singleton w u =
    let u = to_unsigned w u in
    let s = to_signed w u in
    { w; u_lo = u; u_hi = u; s_lo = s; s_hi = s; neq = [] }

  let mem_z z xs = List.exists (Z.equal z) xs

  let tighten (iv : iv) : iv option =
    let w = iv.w in
    let half = half_of w in
    let full = full_of w in
    let u_lo = ref iv.u_lo in
    let u_hi = ref iv.u_hi in
    let s_lo = ref iv.s_lo in
    let s_hi = ref iv.s_hi in
    let neq = iv.neq in
    let rec loop iter =
      if iter > 4 then ()
      else begin
        let old_u_lo = !u_lo
        and old_u_hi = !u_hi
        and old_s_lo = !s_lo
        and old_s_hi = !s_hi in
        (* Signed -> Unsigned *)
        if Z.geq !s_lo Z.zero then begin
          if Z.gt !s_lo !u_lo then u_lo := !s_lo;
          if Z.lt !s_hi !u_hi then u_hi := !s_hi
        end
        else if Z.lt !s_hi Z.zero then begin
          let lo = Z.add !s_lo full and hi = Z.add !s_hi full in
          if Z.gt lo !u_lo then u_lo := lo;
          if Z.lt hi !u_hi then u_hi := hi
        end;
        (* Unsigned -> Signed *)
        if Z.lt !u_hi half then begin
          if Z.gt !u_lo !s_lo then s_lo := !u_lo;
          if Z.lt !u_hi !s_hi then s_hi := !u_hi
        end
        else if Z.geq !u_lo half then begin
          let lo = Z.sub !u_lo full and hi = Z.sub !u_hi full in
          if Z.gt lo !s_lo then s_lo := lo;
          if Z.lt hi !s_hi then s_hi := hi
        end;
        (* Trim neq holes at boundaries *)
        while Z.leq !u_lo !u_hi && mem_z !u_lo neq do
          u_lo := Z.succ !u_lo
        done;
        while Z.leq !u_lo !u_hi && mem_z !u_hi neq do
          u_hi := Z.pred !u_hi
        done;
        while Z.leq !s_lo !s_hi && mem_z (to_unsigned w !s_lo) neq do
          s_lo := Z.succ !s_lo
        done;
        while Z.leq !s_lo !s_hi && mem_z (to_unsigned w !s_hi) neq do
          s_hi := Z.pred !s_hi
        done;
        if
          Z.equal !u_lo old_u_lo && Z.equal !u_hi old_u_hi
          && Z.equal !s_lo old_s_lo && Z.equal !s_hi old_s_hi
        then ()
        else loop (iter + 1)
      end
    in
    loop 0;
    if Z.gt !u_lo !u_hi || Z.gt !s_lo !s_hi then None
    else Some { w; u_lo = !u_lo; u_hi = !u_hi; s_lo = !s_lo; s_hi = !s_hi; neq }

  let meet a b : iv option =
    let neq =
      List.fold_left
        (fun acc z ->
          if mem_z z acc || List.length acc >= 16 then acc else z :: acc )
        a.neq b.neq
    in
    tighten
      { w = a.w
      ; u_lo = Z.max a.u_lo b.u_lo
      ; u_hi = Z.min a.u_hi b.u_hi
      ; s_lo = Z.max a.s_lo b.s_lo
      ; s_hi = Z.min a.s_hi b.s_hi
      ; neq
      }

  let join a b : iv =
    { w = a.w
    ; u_lo = Z.min a.u_lo b.u_lo
    ; u_hi = Z.max a.u_hi b.u_hi
    ; s_lo = Z.min a.s_lo b.s_lo
    ; s_hi = Z.max a.s_hi b.s_hi
    ; neq = List.filter (fun z -> mem_z z b.neq) a.neq
    }

  let bv_width_of (e : Expr.t) : int option =
    match Expr.return_type e with Ty.Ty_bitv w when w > 0 -> Some w | _ -> None

  type env =
    { map : (int, iv) Hashtbl.t
    ; mutable unsat : bool
    }

  let create_env () = { map = Hashtbl.create 64; unsat = false }

  let copy_env env = { map = Hashtbl.copy env.map; unsat = env.unsat }

  let get_raw env e w =
    match Hashtbl.find_opt env.map (Expr.hash e) with
    | Some iv -> iv
    | None -> top w

  let set_iv env e iv =
    let h = Expr.hash e in
    match Hashtbl.find_opt env.map h with
    | None -> (
      match tighten iv with
      | None -> env.unsat <- true
      | Some iv' -> Hashtbl.replace env.map h iv' )
    | Some old -> (
      match meet old iv with
      | None -> env.unsat <- true
      | Some iv' -> Hashtbl.replace env.map h iv' )

  let rec eval_iv env (e : Expr.t) : iv option =
    match Expr.view e with
    | Val (Bitv bv) ->
      let w = Bitvector.numbits bv in
      if w > 0 then Some (singleton w (Bitvector.view bv)) else None
    | _ -> (
      match bv_width_of e with
      | None -> None
      | Some w ->
        let stored = Hashtbl.find_opt env.map (Expr.hash e) in
        let derived =
          match Expr.view e with
          | Binop (Ty_bitv w, Add, a, b) when w > 0 -> (
            match (eval_iv env a, eval_iv env b) with
            | Some ia, Some ib ->
              let u_lo, u_hi =
                let hi = Z.add ia.u_hi ib.u_hi in
                if Z.lt hi (full_of w) then (Z.add ia.u_lo ib.u_lo, hi)
                else (Z.zero, u_max w)
              in
              let s_lo, s_hi =
                let lo = Z.add ia.s_lo ib.s_lo and hi = Z.add ia.s_hi ib.s_hi in
                if Z.geq lo (s_min w) && Z.leq hi (s_max w) then (lo, hi)
                else (s_min w, s_max w)
              in
              tighten { w; u_lo; u_hi; s_lo; s_hi; neq = [] }
            | _ -> None )
          | Binop (Ty_bitv w, Sub, a, b) when w > 0 -> (
            match (eval_iv env a, eval_iv env b) with
            | Some ia, Some ib ->
              let u_lo, u_hi =
                if Z.geq ia.u_lo ib.u_hi then
                  (Z.sub ia.u_lo ib.u_hi, Z.sub ia.u_hi ib.u_lo)
                else (Z.zero, u_max w)
              in
              let s_lo, s_hi =
                let lo = Z.sub ia.s_lo ib.s_hi and hi = Z.sub ia.s_hi ib.s_lo in
                if Z.geq lo (s_min w) && Z.leq hi (s_max w) then (lo, hi)
                else (s_min w, s_max w)
              in
              tighten { w; u_lo; u_hi; s_lo; s_hi; neq = [] }
            | _ -> None )
          | Binop (Ty_bitv w, And, a, b) when w > 0 -> (
            match (eval_iv env a, eval_iv env b) with
            | Some ia, Some ib ->
              let hi = Z.min ia.u_hi ib.u_hi in
              tighten
                { w; u_lo = Z.zero; u_hi = hi; s_lo = s_min w; s_hi = s_max w; neq = [] }
            | _ -> None )
          | Binop (Ty_bitv w, (ShrL | Bvlshr), a, { node = Val (Bitv k); _ })
            when w > 0 -> (
            let kv = Bitvector.view k in
            let shift =
              match Expr.view e with
              | Binop (_, ShrL, _, _) -> Z.to_int (Z.erem kv (Z.of_int w))
              | _ -> if Z.geq kv (Z.of_int w) then w else Z.to_int kv
            in
            if shift >= w then Some (singleton w Z.zero)
            else
              match eval_iv env a with
              | Some ia ->
                tighten
                  { w
                  ; u_lo = Z.shift_right ia.u_lo shift
                  ; u_hi = Z.shift_right ia.u_hi shift
                  ; s_lo = s_min w
                  ; s_hi = s_max w
                  ; neq = []
                  }
              | None -> None )
          | Cvtop (Ty_bitv w, Zero_extend _, a) when w > 0 -> (
            match eval_iv env a with
            | Some ia ->
              tighten
                { w
                ; u_lo = ia.u_lo
                ; u_hi = ia.u_hi
                ; s_lo = s_min w
                ; s_hi = s_max w
                ; neq = ia.neq
                }
            | None -> None )
          | Cvtop (Ty_bitv w, Sign_extend _, a) when w > 0 -> (
            match eval_iv env a with
            | Some ia ->
              tighten
                { w
                ; u_lo = Z.zero
                ; u_hi = u_max w
                ; s_lo = ia.s_lo
                ; s_hi = ia.s_hi
                ; neq = []
                }
            | None -> None )
          | Cvtop (Ty_bitv w, OfBool, _) when w > 0 ->
            if w = 1 then
              Some
                { w = 1
                ; u_lo = Z.zero
                ; u_hi = Z.one
                ; s_lo = Z.minus_one
                ; s_hi = Z.zero
                ; neq = []
                }
            else
              tighten
                { w
                ; u_lo = Z.zero
                ; u_hi = Z.one
                ; s_lo = Z.zero
                ; s_hi = Z.one
                ; neq = []
                }
          | Extract (a, high, low) -> (
            let nw = high - low + 1 in
            if low = 0 then
              match eval_iv env a with
              | Some ia when Z.leq ia.u_hi (u_max nw) ->
                tighten
                  { w = nw
                  ; u_lo = ia.u_lo
                  ; u_hi = ia.u_hi
                  ; s_lo = s_min nw
                  ; s_hi = s_max nw
                  ; neq = []
                  }
              | _ -> Some (top nw)
            else Some (top nw) )
          | Triop (_, Ite, _, t, f) -> (
            match (eval_iv env t, eval_iv env f) with
            | Some it, Some if_ when it.w = if_.w -> Some (join it if_)
            | _ -> None )
          | _ -> None
        in
        match (stored, derived) with
        | Some a, Some b -> meet a b
        | Some a, None -> Some a
        | None, Some b -> Some b
        | None, None -> Some (top w) )

  let refine_relop env (op : Ty.Relop.t) (a : Expr.t) (b : Expr.t) =
    match (eval_iv env a, eval_iv env b) with
    | Some ia, Some ib when ia.w = ib.w ->
      let w = ia.w in
      let base_a = get_raw env a w in
      let base_b = get_raw env b w in
      begin match op with
      | Eq ->
        ( match meet ia ib with
        | None -> env.unsat <- true
        | Some m ->
          set_iv env a m;
          set_iv env b m )
      | Ne ->
        if
          Z.equal ia.u_lo ia.u_hi && Z.equal ib.u_lo ib.u_hi
          && Z.equal ia.u_lo ib.u_lo
        then env.unsat <- true
        else if Z.equal ib.u_lo ib.u_hi then
          let c = ib.u_lo in
          let neq =
            if mem_z c base_a.neq || List.length base_a.neq >= 16 then base_a.neq
            else c :: base_a.neq
          in
          set_iv env a { base_a with neq }
        else if Z.equal ia.u_lo ia.u_hi then
          let c = ia.u_lo in
          let neq =
            if mem_z c base_b.neq || List.length base_b.neq >= 16 then base_b.neq
            else c :: base_b.neq
          in
          set_iv env b { base_b with neq }
      | LtU ->
        set_iv env a { base_a with u_hi = Z.min base_a.u_hi (Z.pred ib.u_hi) };
        set_iv env b { base_b with u_lo = Z.max base_b.u_lo (Z.succ ia.u_lo) }
      | LeU ->
        set_iv env a { base_a with u_hi = Z.min base_a.u_hi ib.u_hi };
        set_iv env b { base_b with u_lo = Z.max base_b.u_lo ia.u_lo }
      | Lt ->
        set_iv env a { base_a with s_hi = Z.min base_a.s_hi (Z.pred ib.s_hi) };
        set_iv env b { base_b with s_lo = Z.max base_b.s_lo (Z.succ ia.s_lo) }
      | Le ->
        set_iv env a { base_a with s_hi = Z.min base_a.s_hi ib.s_hi };
        set_iv env b { base_b with s_lo = Z.max base_b.s_lo ia.s_lo }
      end
    | _ -> ()

  let refine_fact env (e : Expr.t) =
    match Expr.view e with
    | Val False -> env.unsat <- true
    | Relop (_, op, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
      refine_relop env op a b
    | Unop (Ty_bool, Not, inner) -> (
      match Expr.view inner with
      | Relop (_, Eq, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env Ne a b
      | Relop (_, Ne, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env Eq a b
      | Relop (_, Lt, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env Le b a
      | Relop (_, LtU, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env LeU b a
      | Relop (_, Le, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env Lt b a
      | Relop (_, LeU, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env LtU b a
      | _ -> () )
    | _ -> ()

  type tri =
    | AlwaysTrue
    | AlwaysFalse
    | Unknown

  let rec eval_cond env (e : Expr.t) : tri =
    match Expr.view e with
    | Val True -> AlwaysTrue
    | Val False -> AlwaysFalse
    | Unop (Ty_bool, Not, a) -> (
      match eval_cond env a with
      | AlwaysTrue -> AlwaysFalse
      | AlwaysFalse -> AlwaysTrue
      | Unknown -> Unknown )
    | Binop (Ty_bool, And, a, b) -> (
      match eval_cond env a with
      | AlwaysFalse -> AlwaysFalse
      | AlwaysTrue -> eval_cond env b
      | Unknown -> (
        match eval_cond env b with
        | AlwaysFalse -> AlwaysFalse
        | _ -> Unknown ) )
    | Binop (Ty_bool, Or, a, b) -> (
      match eval_cond env a with
      | AlwaysTrue -> AlwaysTrue
      | AlwaysFalse -> eval_cond env b
      | Unknown -> (
        match eval_cond env b with
        | AlwaysTrue -> AlwaysTrue
        | _ -> Unknown ) )
    | Relop (_, op, a, b) when is_non_fp_expr a && is_non_fp_expr b -> (
      match (eval_iv env a, eval_iv env b) with
      | Some ia, Some ib when ia.w = ib.w -> (
        match op with
        | LtU ->
          if Z.lt ia.u_hi ib.u_lo then AlwaysTrue
          else if Z.geq ia.u_lo ib.u_hi then AlwaysFalse
          else Unknown
        | LeU ->
          if Z.leq ia.u_hi ib.u_lo then AlwaysTrue
          else if Z.gt ia.u_lo ib.u_hi then AlwaysFalse
          else Unknown
        | Lt ->
          if Z.lt ia.s_hi ib.s_lo then AlwaysTrue
          else if Z.geq ia.s_lo ib.s_hi then AlwaysFalse
          else Unknown
        | Le ->
          if Z.leq ia.s_hi ib.s_lo then AlwaysTrue
          else if Z.gt ia.s_lo ib.s_hi then AlwaysFalse
          else Unknown
        | Eq ->
          if Z.equal ia.u_lo ia.u_hi && Z.equal ib.u_lo ib.u_hi then
            if Z.equal ia.u_lo ib.u_lo then AlwaysTrue else AlwaysFalse
          else if Z.lt ia.u_hi ib.u_lo || Z.lt ib.u_hi ia.u_lo then AlwaysFalse
          else if Z.equal ib.u_lo ib.u_hi && mem_z ib.u_lo ia.neq then
            AlwaysFalse
          else if Z.equal ia.u_lo ia.u_hi && mem_z ia.u_lo ib.neq then
            AlwaysFalse
          else Unknown
        | Ne -> (
          if Z.equal ia.u_lo ia.u_hi && Z.equal ib.u_lo ib.u_hi then
            if Z.equal ia.u_lo ib.u_lo then AlwaysFalse else AlwaysTrue
          else if Z.lt ia.u_hi ib.u_lo || Z.lt ib.u_hi ia.u_lo then AlwaysTrue
          else if Z.equal ib.u_lo ib.u_hi && mem_z ib.u_lo ia.neq then
            AlwaysTrue
          else if Z.equal ia.u_lo ia.u_hi && mem_z ia.u_lo ib.neq then
            AlwaysTrue
          else Unknown ) )
      | _ -> Unknown )
    | _ -> Unknown

  let build_env (pc : Expr.Set.t) : env =
    let env = create_env () in
    let facts = flatten_set pc in
    for _ = 1 to 2 do
      if not env.unsat then List.iter (refine_fact env) facts
    done;
    env

  let check (pc : Expr.Set.t) (cond : Expr.t) :
    [ `Sat | `Unsat | `Unknown of env ] =
    let env = build_env pc in
    if env.unsat then `Unsat
    else
      match eval_cond env cond with
      | AlwaysTrue -> `Sat
      | AlwaysFalse -> `Unsat
      | Unknown ->
        let env2 = copy_env env in
        let cond_facts = flatten_and cond [] in
        for _ = 1 to 2 do
          if not env2.unsat then List.iter (refine_fact env2) cond_facts
        done;
        if env2.unsat then `Unsat else `Unknown env2
end

(* -------------------------------------------------------------------------- *)
(* S4c: Pairwise Disequality / Distinct-Bucket Domain (Analyses.Inequality)   *)
(* -------------------------------------------------------------------------- *)

module Ineq_domain = struct
  type st =
    { mutable buckets : Expr.Set.t list
    ; mutable eqs : (Expr.t * Expr.t) list
    ; mutable unsat : bool
    }

  let create () = { buckets = []; eqs = []; unsat = false }

  let copy (s : st) = { buckets = s.buckets; eqs = s.eqs; unsat = s.unsat }

  let concrete_distinct (a : Expr.t) (b : Expr.t) : bool =
    match (Expr.view a, Expr.view b) with
    | Val (Bitv va), Val (Bitv vb) ->
      Bitvector.numbits va = Bitvector.numbits vb && not (Bitvector.equal va vb)
    | Val True, Val False | Val False, Val True -> true
    | Val (Int za), Val (Int zb) -> not (Z.equal za zb)
    | _ -> false

  let known_distinct (s : st) (a : Expr.t) (b : Expr.t) : bool =
    if Expr.equal a b then false
    else if concrete_distinct a b then true
    else
      List.exists
        (fun bucket -> Expr.Set.mem a bucket && Expr.Set.mem b bucket)
        s.buckets

  let is_known_bucket (s : st) (set : Expr.Set.t) : bool =
    List.exists (fun b -> Expr.Set.subset set b) s.buckets

  let can_merge (s : st) (set : Expr.Set.t) (b : Expr.Set.t) : bool =
    let s_out = Expr.Set.diff set b in
    let b_out = Expr.Set.diff b set in
    Expr.Set.for_all
      (fun x -> Expr.Set.for_all (known_distinct s x) s_out)
      b_out

  let bucket_exceeds_cardinality (b : Expr.Set.t) : bool =
    let n = Expr.Set.cardinal b in
    if n <= 2 then false
    else
      match Expr.Set.to_list b with
      | [] -> false
      | first :: _ -> (
        let ty = Expr.return_type first in
        let same_ty =
          Expr.Set.for_all (fun e -> Ty.equal (Expr.return_type e) ty) b
        in
        if not same_ty then false
        else
          match ty with
          | Ty.Ty_bool -> n > 2
          | Ty.Ty_bitv w when w > 0 && w <= 8 -> n > 1 lsl w
          | _ -> false )

  let absorb (s : st) (set : Expr.Set.t) =
    if Expr.Set.cardinal set < 2 then ()
    else if is_known_bucket s set then ()
    else begin
      let rec find_merge acc = function
        | [] -> None
        | b :: rest ->
          if (not (Expr.Set.disjoint set b)) && can_merge s set b then
            Some (b, List.rev_append acc rest)
          else find_merge (b :: acc) rest
      in
      let merged, rest =
        match find_merge [] s.buckets with
        | None -> (set, s.buckets)
        | Some (b, rest) ->
          let u = Expr.Set.union b set in
          let rest' =
            List.filter (fun c -> not (Expr.Set.subset c u)) rest
          in
          (u, rest')
      in
      if bucket_exceeds_cardinality merged then s.unsat <- true;
      s.buckets <- merged :: rest
    end

  let add_pair (s : st) (a : Expr.t) (b : Expr.t) =
    if is_non_fp_expr a && is_non_fp_expr b then
      if Expr.equal a b then s.unsat <- true
      else absorb s (Expr.Set.of_list [ a; b ])

  let add_distinct_list (s : st) (es : Expr.t list) =
    if List.for_all is_non_fp_expr es then
      let set = Expr.Set.of_list es in
      if Expr.Set.cardinal set < List.length es then s.unsat <- true
      else absorb s set

  let add_fact (s : st) (e : Expr.t) =
    if not s.unsat then
      match Expr.view e with
      | Val False -> s.unsat <- true
      | Relop (_, Ne, a, b) -> add_pair s a b
      | Relop (_, (Lt | LtU), a, b) -> add_pair s a b
      | Relop (_, Eq, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        if concrete_distinct a b then s.unsat <- true
        else s.eqs <- (a, b) :: s.eqs
      | Naryop (_, Distinct, es) -> add_distinct_list s es
      | Unop (Ty_bool, Not, inner) -> (
        match Expr.view inner with
        | Relop (_, Eq, a, b) -> add_pair s a b
        | Relop (_, (Le | LeU), a, b) -> add_pair s a b
        | Relop (_, Ne, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          if concrete_distinct a b then s.unsat <- true
          else s.eqs <- (a, b) :: s.eqs
        | _ -> () )
      | _ -> ()

  let check_eq_contradictions (s : st) =
    if not s.unsat then
      if List.exists (fun (a, b) -> known_distinct s a b) s.eqs then
        s.unsat <- true

  type tri =
    | AlwaysTrue
    | AlwaysFalse
    | Unknown

  let rec all_pairs_distinct (s : st) = function
    | [] | [ _ ] -> true
    | x :: xs ->
      List.for_all (known_distinct s x) xs && all_pairs_distinct s xs

  let rec eval_cond (s : st) (e : Expr.t) : tri =
    match Expr.view e with
    | Val True -> AlwaysTrue
    | Val False -> AlwaysFalse
    | Unop (Ty_bool, Not, a) -> (
      match eval_cond s a with
      | AlwaysTrue -> AlwaysFalse
      | AlwaysFalse -> AlwaysTrue
      | Unknown -> Unknown )
    | Binop (Ty_bool, And, a, b) -> (
      match eval_cond s a with
      | AlwaysFalse -> AlwaysFalse
      | AlwaysTrue -> eval_cond s b
      | Unknown -> (
        match eval_cond s b with AlwaysFalse -> AlwaysFalse | _ -> Unknown ) )
    | Binop (Ty_bool, Or, a, b) -> (
      match eval_cond s a with
      | AlwaysTrue -> AlwaysTrue
      | AlwaysFalse -> eval_cond s b
      | Unknown -> (
        match eval_cond s b with AlwaysTrue -> AlwaysTrue | _ -> Unknown ) )
    | Naryop (Ty_bool, Logand, es) ->
      List.fold_left
        (fun acc x ->
          match acc with
          | AlwaysFalse -> AlwaysFalse
          | AlwaysTrue -> eval_cond s x
          | Unknown -> (
            match eval_cond s x with
            | AlwaysFalse -> AlwaysFalse
            | _ -> Unknown ) )
        AlwaysTrue es
    | Naryop (Ty_bool, Logor, es) ->
      List.fold_left
        (fun acc x ->
          match acc with
          | AlwaysTrue -> AlwaysTrue
          | AlwaysFalse -> eval_cond s x
          | Unknown -> (
            match eval_cond s x with AlwaysTrue -> AlwaysTrue | _ -> Unknown ) )
        AlwaysFalse es
    | Relop (_, Eq, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
      if Expr.equal a b then AlwaysTrue
      else if known_distinct s a b then AlwaysFalse
      else Unknown
    | Relop (_, Ne, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
      if Expr.equal a b then AlwaysFalse
      else if known_distinct s a b then AlwaysTrue
      else Unknown
    | Relop (_, (Lt | LtU), a, b) when is_non_fp_expr a && is_non_fp_expr b ->
      if Expr.equal a b then AlwaysFalse else Unknown
    | Relop (_, (Le | LeU), a, b) when is_non_fp_expr a && is_non_fp_expr b ->
      if Expr.equal a b then AlwaysTrue else Unknown
    | Naryop (_, Distinct, es) when List.for_all is_non_fp_expr es ->
      let set = Expr.Set.of_list es in
      if Expr.Set.cardinal set < List.length es then AlwaysFalse
      else if all_pairs_distinct s es then AlwaysTrue
      else Unknown
    | _ -> Unknown

  let check (pc : Expr.Set.t) (cond : Expr.t) : [ `Sat | `Unsat | `Unknown ] =
    let s = create () in
    List.iter (add_fact s) (flatten_set pc);
    check_eq_contradictions s;
    if s.unsat then `Unsat
    else
      match eval_cond s cond with
      | AlwaysTrue -> `Sat
      | AlwaysFalse -> `Unsat
      | Unknown ->
        let s2 = copy s in
        List.iter (add_fact s2) (flatten_and cond []);
        check_eq_contradictions s2;
        if s2.unsat then `Unsat else `Unknown
end

(* -------------------------------------------------------------------------- *)
(* S4d: Sound 3-Valued Bitmask Known-Bits Domain (BV8/BV32/BV64/...)          *)
(* -------------------------------------------------------------------------- *)

module Known_bits_domain = struct
  type kb =
    { w : int
    ; set : Z.t (* bits known to be 1 *)
    ; clr : Z.t (* bits known to be 0 *)
    }

  let[@inline] pow2 n = Interval_domain.pow2 n

  let[@inline] full_of w = Interval_domain.full_of w

  let[@inline] mask w = Interval_domain.u_max w

  let top w = { w; set = Z.zero; clr = Z.zero }

  let singleton w v =
    let m = mask w in
    let u = Z.logand v m in
    { w; set = u; clr = Z.logxor m u }

  let[@inline] is_const (k : kb) = Z.equal (Z.logor k.set k.clr) (mask k.w)

  let[@inline] u_min (k : kb) = k.set

  let[@inline] u_max_of (k : kb) = Z.logxor (mask k.w) k.clr

  let s_min_of (k : kb) =
    let sign_bit = pow2 (k.w - 1) in
    if Z.testbit k.clr (k.w - 1) then u_min k
    else Z.sub (Z.logor (u_min k) sign_bit) (full_of k.w)

  let s_max_of (k : kb) =
    let sign_bit = pow2 (k.w - 1) in
    if Z.testbit k.set (k.w - 1) then Z.sub (u_max_of k) (full_of k.w)
    else Z.logand (u_max_of k) (Z.pred sign_bit)

  let meet (a : kb) (b : kb) : kb option =
    let set = Z.logor a.set b.set in
    let clr = Z.logor a.clr b.clr in
    if Z.equal (Z.logand set clr) Z.zero then Some { w = a.w; set; clr }
    else None

  let join (a : kb) (b : kb) : kb =
    { w = a.w; set = Z.logand a.set b.set; clr = Z.logand a.clr b.clr }

  let kb_not (a : kb) : kb = { w = a.w; set = a.clr; clr = a.set }

  let kb_and (a : kb) (b : kb) : kb =
    { w = a.w; set = Z.logand a.set b.set; clr = Z.logor a.clr b.clr }

  let kb_or (a : kb) (b : kb) : kb =
    { w = a.w; set = Z.logor a.set b.set; clr = Z.logand a.clr b.clr }

  let kb_xor (a : kb) (b : kb) : kb =
    let set = Z.logor (Z.logand a.set b.clr) (Z.logand a.clr b.set) in
    let clr = Z.logor (Z.logand a.clr b.clr) (Z.logand a.set b.set) in
    { w = a.w; set; clr }

  let kb_add_carry (a : kb) (b : kb) (carry_in : Z.t) : kb =
    let w = a.w in
    let m = mask w in
    let min_a = u_min a and max_a = u_max_of a in
    let min_b = u_min b and max_b = u_max_of b in
    let sum_min = Z.add (Z.add min_a min_b) carry_in in
    let sum_max = Z.add (Z.add max_a max_b) carry_in in
    let carry_min = Z.logxor sum_min (Z.logxor min_a min_b) in
    let carry_max = Z.logxor sum_max (Z.logxor max_a max_b) in
    let unknown_carry = Z.logxor carry_min carry_max in
    let unknown_a = Z.logxor m (Z.logor a.set a.clr) in
    let unknown_b = Z.logxor m (Z.logor b.set b.clr) in
    let unknown =
      Z.logand m (Z.logor unknown_carry (Z.logor unknown_a unknown_b))
    in
    let known = Z.logxor m unknown in
    let sum_min_m = Z.logand sum_min m in
    let set = Z.logand sum_min_m known in
    let clr = Z.logand (Z.logxor m sum_min_m) known in
    { w; set; clr }

  let kb_add a b = kb_add_carry a b Z.zero

  let kb_sub a b = kb_add_carry a (kb_not b) Z.one

  let kb_neg a = kb_add_carry (kb_not a) (singleton a.w Z.zero) Z.one

  let kb_shl_const (a : kb) (shift : int) : kb =
    let w = a.w in
    if shift <= 0 then a
    else if shift >= w then singleton w Z.zero
    else
      let m = mask w in
      let set = Z.logand (Z.shift_left a.set shift) m in
      let clr = Z.logor (Z.logand (Z.shift_left a.clr shift) m) (mask shift) in
      { w; set; clr }

  let kb_lshr_const (a : kb) (shift : int) : kb =
    let w = a.w in
    if shift <= 0 then a
    else if shift >= w then singleton w Z.zero
    else
      let top_zeros = Z.shift_left (mask shift) (w - shift) in
      let set = Z.shift_right a.set shift in
      let clr = Z.logor (Z.shift_right a.clr shift) top_zeros in
      { w; set; clr }

  let kb_ashr_const (a : kb) (shift : int) : kb =
    let w = a.w in
    if shift <= 0 then a
    else
      let sign_is_1 = Z.testbit a.set (w - 1) in
      let sign_is_0 = Z.testbit a.clr (w - 1) in
      if shift >= w then
        if sign_is_1 then singleton w (mask w)
        else if sign_is_0 then singleton w Z.zero
        else top w
      else
        let top_mask = Z.shift_left (mask shift) (w - shift) in
        let set =
          Z.logor (Z.shift_right a.set shift)
            (if sign_is_1 then top_mask else Z.zero)
        in
        let clr =
          Z.logor (Z.shift_right a.clr shift)
            (if sign_is_0 then top_mask else Z.zero)
        in
        { w; set; clr }

  let trailing_known_zeros (k : kb) : int =
    let not_clr = Z.logxor (mask k.w) k.clr in
    if Z.equal not_clr Z.zero then k.w else min k.w (Z.trailing_zeros not_clr)

  let kb_mul (a : kb) (b : kb) : kb =
    let w = a.w in
    if is_const a && is_const b then singleton w (Z.mul a.set b.set)
    else if is_const b then begin
      let c = b.set in
      let acc = ref (singleton w Z.zero) in
      for i = 0 to w - 1 do
        if Z.testbit c i then acc := kb_add !acc (kb_shl_const a i)
      done;
      !acc
    end
    else if is_const a then begin
      let c = a.set in
      let acc = ref (singleton w Z.zero) in
      for i = 0 to w - 1 do
        if Z.testbit c i then acc := kb_add !acc (kb_shl_const b i)
      done;
      !acc
    end
    else begin
      let tz_a = trailing_known_zeros a in
      let tz_b = trailing_known_zeros b in
      let tz = min w (tz_a + tz_b) in
      let clr_lo = mask tz in
      let set =
        if tz < w && Z.testbit a.set tz_a && Z.testbit b.set tz_b then pow2 tz
        else Z.zero
      in
      let max_prod = Z.mul (u_max_of a) (u_max_of b) in
      let clr_hi =
        if Z.lt max_prod (full_of w) then
          let hi = Z.numbits max_prod in
          if hi < w then Z.logxor (mask w) (mask hi) else Z.zero
        else Z.zero
      in
      { w; set; clr = Z.logor clr_lo clr_hi }
    end

  let bv_width_of (e : Expr.t) : int option =
    match Expr.return_type e with Ty.Ty_bitv w when w > 0 -> Some w | _ -> None

  type env =
    { map : (int, kb) Hashtbl.t
    ; mutable unsat : bool
    }

  let create_env () = { map = Hashtbl.create 64; unsat = false }

  let copy_env env = { map = Hashtbl.copy env.map; unsat = env.unsat }

  let set_kb env (e : Expr.t) (k : kb) =
    if not env.unsat then
      let m = mask k.w in
      let k = { w = k.w; set = Z.logand k.set m; clr = Z.logand k.clr m } in
      if not (Z.equal (Z.logand k.set k.clr) Z.zero) then env.unsat <- true
      else
        let h = Expr.hash e in
        match Hashtbl.find_opt env.map h with
        | None -> Hashtbl.replace env.map h k
        | Some old -> (
          match meet old k with
          | None -> env.unsat <- true
          | Some k' -> Hashtbl.replace env.map h k' )

  type tri =
    | AlwaysTrue
    | AlwaysFalse
    | Unknown

  let rec eval_kb env (e : Expr.t) : kb option =
    match Expr.view e with
    | Val (Bitv bv) ->
      let w = Bitvector.numbits bv in
      if w > 0 then Some (singleton w (Bitvector.view bv)) else None
    | _ -> (
      match bv_width_of e with
      | None -> None
      | Some w ->
        let stored = Hashtbl.find_opt env.map (Expr.hash e) in
        let derived =
          match Expr.view e with
          | Unop (Ty_bitv w', Not, a) when w' = w ->
            Option.map kb_not (eval_kb env a)
          | Unop (Ty_bitv w', Neg, a) when w' = w ->
            Option.map kb_neg (eval_kb env a)
          | Binop (Ty_bitv w', And, a, b) when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && kb.w = w -> Some (kb_and ka kb)
            | _ -> None )
          | Binop (Ty_bitv w', Or, a, b) when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && kb.w = w -> Some (kb_or ka kb)
            | _ -> None )
          | Binop (Ty_bitv w', Xor, a, b) when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && kb.w = w -> Some (kb_xor ka kb)
            | _ -> None )
          | Binop (Ty_bitv w', Add, a, b) when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && kb.w = w -> Some (kb_add ka kb)
            | _ -> None )
          | Binop (Ty_bitv w', Sub, a, b) when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && kb.w = w -> Some (kb_sub ka kb)
            | _ -> None )
          | Binop (Ty_bitv w', Mul, a, b) when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && kb.w = w -> Some (kb_mul ka kb)
            | _ -> None )
          | Binop (Ty_bitv w', ((Shl | Bvshl | ShrL | Bvlshr | ShrA | Bvashr) as op), a, b)
            when w' = w -> (
            match (eval_kb env a, eval_kb env b) with
            | Some ka, Some kb when ka.w = w && is_const kb ->
              let kv = kb.set in
              let shift =
                match op with
                | Shl | ShrL | ShrA -> Z.to_int (Z.erem kv (Z.of_int w))
                | _ -> if Z.geq kv (Z.of_int w) then w else Z.to_int kv
              in
              begin match op with
              | Shl | Bvshl -> Some (kb_shl_const ka shift)
              | ShrL | Bvlshr -> Some (kb_lshr_const ka shift)
              | ShrA | Bvashr -> Some (kb_ashr_const ka shift)
              | _ -> None
              end
            | _ -> None )
          | Extract (a, high, low) when 0 <= low && low <= high -> (
            match eval_kb env a with
            | Some ka when high < ka.w && high - low + 1 = w ->
              let m = mask w in
              Some
                { w
                ; set = Z.logand (Z.shift_right ka.set low) m
                ; clr = Z.logand (Z.shift_right ka.clr low) m
                }
            | _ -> None )
          | Concat (msb, lsb) -> (
            match (eval_kb env msb, eval_kb env lsb) with
            | Some km, Some kl when km.w + kl.w = w ->
              Some
                { w
                ; set = Z.logor (Z.shift_left km.set kl.w) kl.set
                ; clr = Z.logor (Z.shift_left km.clr kl.w) kl.clr
                }
            | _ -> None )
          | Cvtop (Ty_bitv w', Zero_extend ext, a) when w' = w && ext >= 0 -> (
            match eval_kb env a with
            | Some ka when ka.w + ext = w ->
              let top_zeros = Z.shift_left (mask ext) ka.w in
              Some { w; set = ka.set; clr = Z.logor ka.clr top_zeros }
            | _ -> None )
          | Cvtop (Ty_bitv w', Sign_extend ext, a) when w' = w && ext >= 0 -> (
            match eval_kb env a with
            | Some ka when ka.w > 0 && ka.w + ext = w ->
              let top_mask = Z.shift_left (mask ext) ka.w in
              if Z.testbit ka.set (ka.w - 1) then
                Some { w; set = Z.logor ka.set top_mask; clr = ka.clr }
              else if Z.testbit ka.clr (ka.w - 1) then
                Some { w; set = ka.set; clr = Z.logor ka.clr top_mask }
              else Some { w; set = ka.set; clr = ka.clr }
            | _ -> None )
          | Cvtop (Ty_bitv 32, WrapI64, a) when w = 32 -> (
            match eval_kb env a with
            | Some ka when ka.w >= 32 ->
              let m = mask 32 in
              Some { w = 32; set = Z.logand ka.set m; clr = Z.logand ka.clr m }
            | _ -> None )
          | Cvtop (Ty_bitv w', OfBool, b) when w' = w -> (
            match eval_cond env b with
            | AlwaysTrue -> Some (singleton w Z.one)
            | AlwaysFalse -> Some (singleton w Z.zero)
            | Unknown ->
              Some { w; set = Z.zero; clr = Z.logxor (mask w) Z.one } )
          | Triop (_, Ite, c, t, f) -> (
            match eval_cond env c with
            | AlwaysTrue -> eval_kb env t
            | AlwaysFalse -> eval_kb env f
            | Unknown -> (
              match (eval_kb env t, eval_kb env f) with
              | Some kt, Some kf when kt.w = w && kf.w = w -> Some (join kt kf)
              | _ -> None ) )
          | _ -> None
        in
        match (stored, derived) with
        | Some a, Some b -> (
          match meet a b with
          | Some m -> Some m
          | None ->
            env.unsat <- true;
            None )
        | Some a, None -> Some a
        | None, Some b -> Some b
        | None, None -> Some (top w) )

  and eval_cond env (e : Expr.t) : tri =
    match Expr.view e with
    | Val True -> AlwaysTrue
    | Val False -> AlwaysFalse
    | Unop (Ty_bool, Not, a) -> (
      match eval_cond env a with
      | AlwaysTrue -> AlwaysFalse
      | AlwaysFalse -> AlwaysTrue
      | Unknown -> Unknown )
    | Binop (Ty_bool, And, a, b) -> (
      match eval_cond env a with
      | AlwaysFalse -> AlwaysFalse
      | AlwaysTrue -> eval_cond env b
      | Unknown -> (
        match eval_cond env b with AlwaysFalse -> AlwaysFalse | _ -> Unknown ) )
    | Binop (Ty_bool, Or, a, b) -> (
      match eval_cond env a with
      | AlwaysTrue -> AlwaysTrue
      | AlwaysFalse -> eval_cond env b
      | Unknown -> (
        match eval_cond env b with AlwaysTrue -> AlwaysTrue | _ -> Unknown ) )
    | Naryop (Ty_bool, Logand, es) ->
      List.fold_left
        (fun acc x ->
          match acc with
          | AlwaysFalse -> AlwaysFalse
          | AlwaysTrue -> eval_cond env x
          | Unknown -> (
            match eval_cond env x with
            | AlwaysFalse -> AlwaysFalse
            | _ -> Unknown ) )
        AlwaysTrue es
    | Naryop (Ty_bool, Logor, es) ->
      List.fold_left
        (fun acc x ->
          match acc with
          | AlwaysTrue -> AlwaysTrue
          | AlwaysFalse -> eval_cond env x
          | Unknown -> (
            match eval_cond env x with AlwaysTrue -> AlwaysTrue | _ -> Unknown ) )
        AlwaysFalse es
    | Cvtop (_, ToBool, a) -> (
      match eval_kb env a with
      | Some ka ->
        if not (Z.equal ka.set Z.zero) then AlwaysTrue
        else if Z.equal ka.clr (mask ka.w) then AlwaysFalse
        else Unknown
      | None -> Unknown )
    | Relop (_, op, a, b) when is_non_fp_expr a && is_non_fp_expr b -> (
      match (eval_kb env a, eval_kb env b) with
      | Some ka, Some kb when ka.w = kb.w -> (
        match op with
        | Eq ->
          if
            (not (Z.equal (Z.logand ka.set kb.clr) Z.zero))
            || not (Z.equal (Z.logand ka.clr kb.set) Z.zero)
          then AlwaysFalse
          else if is_const ka && is_const kb && Z.equal ka.set kb.set then
            AlwaysTrue
          else Unknown
        | Ne ->
          if
            (not (Z.equal (Z.logand ka.set kb.clr) Z.zero))
            || not (Z.equal (Z.logand ka.clr kb.set) Z.zero)
          then AlwaysTrue
          else if is_const ka && is_const kb && Z.equal ka.set kb.set then
            AlwaysFalse
          else Unknown
        | LtU ->
          if Z.lt (u_max_of ka) (u_min kb) then AlwaysTrue
          else if Z.geq (u_min ka) (u_max_of kb) then AlwaysFalse
          else Unknown
        | LeU ->
          if Z.leq (u_max_of ka) (u_min kb) then AlwaysTrue
          else if Z.gt (u_min ka) (u_max_of kb) then AlwaysFalse
          else Unknown
        | Lt ->
          if Z.lt (s_max_of ka) (s_min_of kb) then AlwaysTrue
          else if Z.geq (s_min_of ka) (s_max_of kb) then AlwaysFalse
          else Unknown
        | Le ->
          if Z.leq (s_max_of ka) (s_min_of kb) then AlwaysTrue
          else if Z.gt (s_min_of ka) (s_max_of kb) then AlwaysFalse
          else Unknown )
      | _ -> Unknown )
    | _ -> Unknown

  let rec propagate_down env (e : Expr.t) (m : kb) =
    if not env.unsat then
      let w = m.w in
      match Expr.view e with
      | Binop (Ty_bitv w', And, x, y) when w' = w -> (
        match (eval_kb env x, eval_kb env y) with
        | Some kx, Some ky when kx.w = w && ky.w = w ->
          let x_k = { w; set = m.set; clr = Z.logand m.clr ky.set } in
          let y_k = { w; set = m.set; clr = Z.logand m.clr kx.set } in
          set_kb env x x_k;
          set_kb env y y_k;
          if not (Z.equal x_k.set Z.zero && Z.equal x_k.clr Z.zero) then
            propagate_down env x x_k;
          if not (Z.equal y_k.set Z.zero && Z.equal y_k.clr Z.zero) then
            propagate_down env y y_k
        | _ -> () )
      | Binop (Ty_bitv w', Or, x, y) when w' = w -> (
        match (eval_kb env x, eval_kb env y) with
        | Some kx, Some ky when kx.w = w && ky.w = w ->
          let x_k = { w; set = Z.logand m.set ky.clr; clr = m.clr } in
          let y_k = { w; set = Z.logand m.set kx.clr; clr = m.clr } in
          set_kb env x x_k;
          set_kb env y y_k;
          if not (Z.equal x_k.set Z.zero && Z.equal x_k.clr Z.zero) then
            propagate_down env x x_k;
          if not (Z.equal y_k.set Z.zero && Z.equal y_k.clr Z.zero) then
            propagate_down env y y_k
        | _ -> () )
      | Binop (Ty_bitv w', Xor, x, y) when w' = w -> (
        match (eval_kb env x, eval_kb env y) with
        | Some kx, Some ky when kx.w = w && ky.w = w ->
          let x_k = kb_xor m ky in
          let y_k = kb_xor m kx in
          set_kb env x x_k;
          set_kb env y y_k
        | _ -> () )
      | Unop (Ty_bitv w', Not, x) when w' = w ->
        let x_k = kb_not m in
        set_kb env x x_k;
        propagate_down env x x_k
      | Unop (Ty_bitv w', Neg, x) when w' = w -> set_kb env x (kb_neg m)
      | Binop (Ty_bitv w', Add, x, y) when w' = w -> (
        match (eval_kb env x, eval_kb env y) with
        | Some kx, Some ky when kx.w = w && ky.w = w ->
          if is_const ky then set_kb env x (kb_sub m ky);
          if is_const kx then set_kb env y (kb_sub m kx)
        | _ -> () )
      | Binop (Ty_bitv w', Sub, x, y) when w' = w -> (
        match (eval_kb env x, eval_kb env y) with
        | Some kx, Some ky when kx.w = w && ky.w = w ->
          if is_const ky then set_kb env x (kb_add m ky);
          if is_const kx then set_kb env y (kb_sub kx m)
        | _ -> () )
      | Extract (x, high, low) when 0 <= low && low <= high -> (
        match bv_width_of x with
        | Some xw when high < xw && high - low + 1 = w ->
          set_kb env x
            { w = xw
            ; set = Z.shift_left m.set low
            ; clr = Z.shift_left m.clr low
            }
        | _ -> () )
      | Concat (msb, lsb) -> (
        match (bv_width_of msb, bv_width_of lsb) with
        | Some wm, Some wl when wm + wl = w ->
          let ml = mask wl in
          set_kb env lsb
            { w = wl; set = Z.logand m.set ml; clr = Z.logand m.clr ml };
          set_kb env msb
            { w = wm
            ; set = Z.shift_right m.set wl
            ; clr = Z.shift_right m.clr wl
            }
        | _ -> () )
      | Cvtop (Ty_bitv w', Zero_extend ext, x) when w' = w && ext >= 0 -> (
        match bv_width_of x with
        | Some xw when xw + ext = w ->
          let top_mask = Z.shift_left (mask ext) xw in
          if not (Z.equal (Z.logand m.set top_mask) Z.zero) then
            env.unsat <- true
          else
            let xm = mask xw in
            set_kb env x
              { w = xw; set = Z.logand m.set xm; clr = Z.logand m.clr xm }
        | _ -> () )
      | Cvtop (Ty_bitv w', Sign_extend ext, x) when w' = w && ext >= 0 -> (
        match bv_width_of x with
        | Some xw when xw > 0 && xw + ext = w ->
          let sign_region = Z.logxor (mask w) (mask (xw - 1)) in
          let has_set = not (Z.equal (Z.logand m.set sign_region) Z.zero) in
          let has_clr = not (Z.equal (Z.logand m.clr sign_region) Z.zero) in
          if has_set && has_clr then env.unsat <- true
          else
            let xm = mask xw in
            let s_bit = pow2 (xw - 1) in
            let x_set =
              Z.logor (Z.logand m.set xm) (if has_set then s_bit else Z.zero)
            in
            let x_clr =
              Z.logor (Z.logand m.clr xm) (if has_clr then s_bit else Z.zero)
            in
            set_kb env x { w = xw; set = x_set; clr = x_clr }
        | _ -> () )
      | Cvtop (Ty_bitv w', OfBool, _) when w' = w ->
        let hi_mask = Z.logxor (mask w) Z.one in
        if not (Z.equal (Z.logand m.set hi_mask) Z.zero) then env.unsat <- true
      | _ -> ()

  let refine_ne_const env (x : Expr.t) (kx : kb) (c : Z.t) =
    let w = kx.w in
    let m = mask w in
    let unknown = Z.logxor m (Z.logor kx.set kx.clr) in
    if Z.equal unknown Z.zero then begin
      if Z.equal kx.set c then env.unsat <- true
    end
    else if Z.popcount unknown = 1 then
      let known_matches =
        Z.equal (Z.logand c kx.set) kx.set
        && Z.equal (Z.logand c kx.clr) Z.zero
      in
      if known_matches then
        (* Only two values possible; excluding c forces the single unknown bit
           to the opposite of c's bit at that position. *)
        let c_bit = Z.logand c unknown in
        if Z.equal c_bit Z.zero then
          set_kb env x { w; set = unknown; clr = Z.zero }
        else set_kb env x { w; set = Z.zero; clr = unknown }

  let refine_relop env (op : Ty.Relop.t) (a : Expr.t) (b : Expr.t) =
    if not env.unsat then
      match (eval_kb env a, eval_kb env b) with
      | Some ka, Some kb when ka.w = kb.w -> (
        let w = ka.w in
        let m = mask w in
        match op with
        | Eq -> (
          match meet ka kb with
          | None -> env.unsat <- true
          | Some k ->
            set_kb env a k;
            set_kb env b k;
            propagate_down env a k;
            propagate_down env b k )
        | Ne ->
          if is_const kb then refine_ne_const env a ka kb.set;
          if is_const ka then refine_ne_const env b kb ka.set
        | LtU ->
          if Z.geq (u_min ka) (u_max_of kb) then env.unsat <- true
          else begin
            let ub = Z.pred (u_max_of kb) in
            if Z.lt ub Z.zero then env.unsat <- true
            else begin
              let nb = Z.numbits ub in
              if nb < w then
                let hi_clr = Z.logxor m (mask nb) in
                set_kb env a { w; set = Z.zero; clr = hi_clr }
            end;
            let lb = Z.succ (u_min ka) in
            if Z.gt lb m then env.unsat <- true
            else begin
              let nb = Z.numbits (Z.logxor m lb) in
              if nb < w then
                let hi_set = Z.logxor m (mask nb) in
                set_kb env b { w; set = hi_set; clr = Z.zero }
            end
          end
        | LeU ->
          if Z.gt (u_min ka) (u_max_of kb) then env.unsat <- true
          else begin
            let ub = u_max_of kb in
            let nb = Z.numbits ub in
            if nb < w then
              let hi_clr = Z.logxor m (mask nb) in
              set_kb env a { w; set = Z.zero; clr = hi_clr };
            let lb = u_min ka in
            let nb_b = Z.numbits (Z.logxor m lb) in
            if nb_b < w then
              let hi_set = Z.logxor m (mask nb_b) in
              set_kb env b { w; set = hi_set; clr = Z.zero }
          end
        | Lt ->
          if Z.geq (s_min_of ka) (s_max_of kb) then env.unsat <- true
          else begin
            let sign = pow2 (w - 1) in
            if Z.leq (s_max_of kb) Z.zero then
              set_kb env a { w; set = sign; clr = Z.zero };
            if Z.geq (s_min_of ka) Z.zero then
              set_kb env b { w; set = Z.zero; clr = sign }
          end
        | Le ->
          if Z.gt (s_min_of ka) (s_max_of kb) then env.unsat <- true
          else begin
            let sign = pow2 (w - 1) in
            if Z.lt (s_max_of kb) Z.zero then
              set_kb env a { w; set = sign; clr = Z.zero };
            if Z.geq (s_min_of ka) Z.zero then
              set_kb env b { w; set = Z.zero; clr = sign }
          end )
      | _ -> ()

  let refine_fact env (e : Expr.t) =
    if not env.unsat then
      match Expr.view e with
      | Val False -> env.unsat <- true
      | Cvtop (_, ToBool, a) -> (
        match eval_kb env a with
        | Some ka -> refine_ne_const env a ka Z.zero
        | None -> () )
      | Relop (_, op, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
        refine_relop env op a b
      | Unop (Ty_bool, Not, inner) -> (
        match Expr.view inner with
        | Cvtop (_, ToBool, a) -> (
          match bv_width_of a with
          | Some w ->
            let z = singleton w Z.zero in
            set_kb env a z;
            propagate_down env a z
          | None -> () )
        | Relop (_, Eq, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          refine_relop env Ne a b
        | Relop (_, Ne, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          refine_relop env Eq a b
        | Relop (_, Lt, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          refine_relop env Le b a
        | Relop (_, LtU, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          refine_relop env LeU b a
        | Relop (_, Le, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          refine_relop env Lt b a
        | Relop (_, LeU, a, b) when is_non_fp_expr a && is_non_fp_expr b ->
          refine_relop env LtU b a
        | _ -> () )
      | _ -> ()

  let simplify_expr env (e : Expr.t) : Expr.t =
    let memo : (int, Expr.t) Hashtbl.t = Hashtbl.create 64 in
    let rec go (e : Expr.t) : Expr.t =
      let h = Expr.hash e in
      match Hashtbl.find_opt memo h with
      | Some r -> r
      | None ->
        let r =
          match Expr.view e with
          | Val _ | Ptr _ | Binder _ | List _ | App _ -> e
          | _ -> (
            match Expr.return_type e with
            | Ty.Ty_bool -> (
              match eval_cond env e with
              | AlwaysTrue -> expr_true
              | AlwaysFalse -> expr_false
              | Unknown -> rebuild e )
            | Ty.Ty_bitv w when w > 0 -> (
              match eval_kb env e with
              | Some k when is_const k ->
                Expr.value (Value.Bitv (Bitvector.make k.set w))
              | _ -> rebuild e )
            | _ -> rebuild e )
        in
        Hashtbl.replace memo h r;
        r
    and rebuild e =
      match Expr.view e with
      | Val _ | Symbol _ | Ptr _ | Binder _ | List _ | App _ -> e
      | Unop (ty, op, a) ->
        let a' = go a in
        if Expr.equal a a' then e else Expr.unop ty op a'
      | Binop (ty, op, a, b) ->
        let a' = go a and b' = go b in
        if Expr.equal a a' && Expr.equal b b' then e
        else Expr.binop ty op a' b'
      | Triop (ty, op, a, b, c) ->
        let a' = go a and b' = go b and c' = go c in
        if Expr.equal a a' && Expr.equal b b' && Expr.equal c c' then e
        else Expr.triop ty op a' b' c'
      | Relop (ty, op, a, b) ->
        let a' = go a and b' = go b in
        if Expr.equal a a' && Expr.equal b b' then e
        else Expr.relop ty op a' b'
      | Cvtop (ty, op, a) ->
        let a' = go a in
        if Expr.equal a a' then e else Expr.cvtop ty op a'
      | Naryop (ty, op, es) ->
        let es' = List.map go es in
        if List.equal Expr.equal es es' then e else Expr.naryop ty op es'
      | Extract (a, high, low) ->
        let a' = go a in
        if Expr.equal a a' then e else Expr.extract a' ~high ~low
      | Concat (a, b) ->
        let a' = go a and b' = go b in
        if Expr.equal a a' && Expr.equal b b' then e else Expr.concat a' b'
    in
    go e

  let build_env (pc : Expr.Set.t) : env =
    let env = create_env () in
    let facts = flatten_set pc in
    for _ = 1 to 2 do
      if not env.unsat then List.iter (refine_fact env) facts
    done;
    env

  let check (pc : Expr.Set.t) (cond : Expr.t) :
    [ `Sat | `Unsat | `Simplified of Expr.t ] =
    let env = build_env pc in
    if env.unsat then `Unsat
    else
      match eval_cond env cond with
      | AlwaysTrue -> `Sat
      | AlwaysFalse -> `Unsat
      | Unknown ->
        let env2 = copy_env env in
        let cond_facts = flatten_and cond [] in
        for _ = 1 to 2 do
          if not env2.unsat then List.iter (refine_fact env2) cond_facts
        done;
        if env2.unsat then `Unsat
        else
          let cond' = simplify_expr env cond in
          match Expr.view cond' with
          | Val True -> `Sat
          | Val False -> `Unsat
          | _ -> `Simplified cond'
end

(* -------------------------------------------------------------------------- *)
(* S7: Alpha-Renaming Canonical Query Key                                     *)
(* -------------------------------------------------------------------------- *)

module Alpha = struct
  let[@inline] combine h v = (h * 33) + v

  (* Symbol-name-independent structural hash *)
  let rec shape_hash (e : Expr.t) : int =
    match Expr.view e with
    | Val v -> combine 1 (Value.hash v)
    | Ptr { base; offset } -> combine 2 (combine (Bitvector.hash base) (shape_hash offset))
    | Symbol s -> combine 3 (Ty.hash (Symbol.type_of s))
    | List es -> List.fold_left (fun h x -> combine h (shape_hash x)) 4 es
    | App (s, es) ->
      List.fold_left (fun h x -> combine h (shape_hash x)) (combine 5 (Symbol.hash s)) es
    | Unop (ty, op, a) ->
      combine 6 (combine (Ty.hash ty) (combine (Ty.Unop.hash op) (shape_hash a)))
    | Binop (ty, op, a, b) ->
      combine 7
        (combine (Ty.hash ty)
           (combine (Ty.Binop.hash op) (combine (shape_hash a) (shape_hash b))) )
    | Triop (ty, op, a, b, c) ->
      combine 8
        (combine (Ty.hash ty)
           (combine (Ty.Triop.hash op)
              (combine (shape_hash a) (combine (shape_hash b) (shape_hash c))) ) )
    | Relop (ty, op, a, b) ->
      combine 9
        (combine (Ty.hash ty)
           (combine (Ty.Relop.hash op) (combine (shape_hash a) (shape_hash b))) )
    | Cvtop (ty, op, a) ->
      combine 10 (combine (Ty.hash ty) (combine (Ty.Cvtop.hash op) (shape_hash a)))
    | Naryop (ty, op, es) ->
      List.fold_left
        (fun h x -> combine h (shape_hash x))
        (combine 11 (combine (Ty.hash ty) (Ty.Naryop.hash op)))
        es
    | Extract (a, hi, lo) -> combine 12 (combine (shape_hash a) (combine hi lo))
    | Concat (a, b) -> combine 13 (combine (shape_hash a) (shape_hash b))
    | Binder (b, vs, body) ->
      combine 14 (combine (Binder.hash b) (combine (List.length vs) (shape_hash body)))

  let canonicalize_set (query : Expr.Set.t) : Expr.Set.t =
    let items =
      Expr.Set.to_list query
      |> List.map (fun e -> (shape_hash e, e))
      |> List.sort (fun (h1, e1) (h2, e2) ->
        let c = Int.compare h1 h2 in
        if c <> 0 then c else Expr.compare e1 e2 )
    in
    let sym_map : (Symbol.t, Symbol.t) Hashtbl.t = Hashtbl.create 16 in
    let next_id = ref 0 in
    let rename_sym (s : Symbol.t) : Symbol.t =
      match Hashtbl.find_opt sym_map s with
      | Some s' -> s'
      | None ->
        let id = !next_id in
        incr next_id;
        let s' = Symbol.make_const (Symbol.type_of s) (Fmt.str "__a%d" id) in
        Hashtbl.replace sym_map s s';
        s'
    in
    let memo : (int, Expr.t) Hashtbl.t = Hashtbl.create 64 in
    let rec rename_expr (bound : (Symbol.t * Symbol.t) list) (depth : int)
      (e : Expr.t) : Expr.t =
      let top_level = match bound with [] -> true | _ -> false in
      let h = Expr.hash e in
      match if top_level then Hashtbl.find_opt memo h else None with
      | Some r -> r
      | None ->
        let go = rename_expr bound depth in
        let r =
          match Expr.view e with
          | Val _ -> e
          | Symbol s -> (
            match List.find_opt (fun (k, _) -> Symbol.equal k s) bound with
            | Some (_, s') -> Expr.symbol s'
            | None -> Expr.symbol (rename_sym s) )
          | Ptr { base; offset } ->
            Expr.ptr (Bitvector.to_int32 base) (go offset)
          | List es -> Expr.list (List.map go es)
          | App (s, es) -> Expr.app s (List.map go es)
          | Unop (ty, op, a) -> Expr.raw_unop ty op (go a)
          | Binop (ty, op, a, b) -> Expr.raw_binop ty op (go a) (go b)
          | Triop (ty, op, a, b, c) ->
            Expr.raw_triop ty op (go a) (go b) (go c)
          | Relop (ty, op, a, b) -> Expr.raw_relop ty op (go a) (go b)
          | Cvtop (ty, op, a) -> Expr.raw_cvtop ty op (go a)
          | Naryop (ty, op, es) -> Expr.raw_naryop ty op (List.map go es)
          | Extract (a, high, low) -> Expr.raw_extract (go a) ~high ~low
          | Concat (a, b) -> Expr.raw_concat (go a) (go b)
          | Binder (b, vs, body) ->
            let bound', depth', vs_rev =
              List.fold_left
                (fun (bnd, d, acc) v ->
                  match Expr.view v with
                  | Symbol s ->
                    let s' =
                      Symbol.make_const (Symbol.type_of s) (Fmt.str "__b%d" d)
                    in
                    ((s, s') :: bnd, d + 1, Expr.symbol s' :: acc)
                  | _ -> (bnd, d, rename_expr bnd d v :: acc) )
                (bound, depth, []) vs
            in
            Expr.binder b (List.rev vs_rev) (rename_expr bound' depth' body)
        in
        if top_level then Hashtbl.replace memo h r;
        r
    in
    List.fold_left
      (fun acc (_, e) -> Expr.Set.add (rename_expr [] 0 e) acc)
      Expr.Set.empty items
end

(* -------------------------------------------------------------------------- *)
(* S8 / G2: Total Sound Concrete Evaluator, Trivial-Model & Cex-Cache         *)
(* -------------------------------------------------------------------------- *)

module Concrete_eval = struct
  let opposite_signed_zeros (v1 : Value.t) (v2 : Value.t) =
    let is_zero = function
      | Value.Num (F32 f) ->
        Prelude.Int32.equal f 0l || Prelude.Int32.equal f Prelude.Int32.min_int
      | Value.Num (F64 f) ->
        Prelude.Int64.equal f 0L || Prelude.Int64.equal f Prelude.Int64.min_int
      | _ -> false
    in
    let is_neg = function
      | Value.Num (F32 f) -> Prelude.Int32.compare f 0l < 0
      | Value.Num (F64 f) -> Prelude.Int64.compare f 0L < 0
      | _ -> false
    in
    is_zero v1 && is_zero v2 && not (Bool.equal (is_neg v1) (is_neg v2))

  let default_val_of_ty (ty : Ty.t) (seed : int) : Value.t option =
    match ty with
    | Ty_bool -> Some (if seed land 1 = 0 then Value.False else Value.True)
    | Ty_bitv w when w > 0 ->
      let z =
        match seed with
        | 0 -> Z.zero
        | 1 -> Z.one
        | 2 -> Z.minus_one
        | n -> Z.of_int n
      in
      Some (Value.Bitv (Bitvector.make z w))
    | Ty_int -> Some (Value.Int (Z.of_int seed))
    | Ty_real -> Some (Value.Real (Float.of_int seed))
    | Ty_fp 32 ->
      let f =
        match seed with
        | 0 -> 0l
        | 1 -> Prelude.Int32.bits_of_float 1.0
        | 2 -> Prelude.Int32.bits_of_float (-1.0)
        | n -> Prelude.Int32.bits_of_float (Float.of_int n)
      in
      Some (Value.Num (F32 f))
    | Ty_fp 64 ->
      let f =
        match seed with
        | 0 -> 0L
        | 1 -> Prelude.Int64.bits_of_float 1.0
        | 2 -> Prelude.Int64.bits_of_float (-1.0)
        | n -> Prelude.Int64.bits_of_float (Float.of_int n)
      in
      Some (Value.Num (F64 f))
    | _ -> None

  let eval_expr (lookup : Symbol.t -> Value.t option) (e : Expr.t) :
    Value.t option =
    let memo : (int, Value.t option) Hashtbl.t = Hashtbl.create 64 in
    let rec go (e : Expr.t) : Value.t option =
      let h = Expr.hash e in
      match Hashtbl.find_opt memo h with
      | Some r -> r
      | None ->
        let r =
          try
            match Expr.view e with
            | Val v -> Some v
            | Symbol s -> lookup s
            | Ptr _ | Binder _ | App _ | List _ -> None
            | Unop (ty, op, a) -> (
              match op with
              | Regexp_loop _ | Regexp_star | Regexp_plus | Regexp_opt
              | Regexp_comp | Array_const ->
                None
              | _ -> (
                match go a with
                | Some va -> Some (Eval.unop ty op va)
                | None -> None ) )
            | Binop (Ty_bool, And, a, b) -> (
              match go a with
              | Some Value.False -> Some Value.False
              | Some Value.True -> go b
              | _ -> None )
            | Binop (Ty_bool, Or, a, b) -> (
              match go a with
              | Some Value.True -> Some Value.True
              | Some Value.False -> go b
              | _ -> None )
            | Binop (ty, op, a, b) -> (
              match op with
              | String_in_re | Regexp_range | Select -> None
              | _ -> (
                match (go a, go b) with
                | Some va, Some vb -> (
                  match op with
                  | (Fp_min | Fp_max) when opposite_signed_zeros va vb -> None
                  | _ -> Some (Eval.binop ty op va vb) )
                | _ -> None ) )
            | Triop (ty, Ite, c, t, f) -> (
              match go c with
              | Some Value.True -> go t
              | Some Value.False -> go f
              | _ ->
                let _ = ty in
                None )
            | Triop (_, _, _, _, _) -> None
            | Relop (ty, op, a, b) -> (
              match (go a, go b) with
              | Some va, Some vb -> (
                match (va, vb) with
                | Value.Array _, _ | _, Value.Array _ -> None
                | _ ->
                  Some (if Eval.relop ty op va vb then Value.True else Value.False) )
              | _ -> None )
            | Cvtop (ty, op, a) -> (
              match op with
              | String_to_re -> None
              | _ -> (
                match go a with
                | Some va -> Some (Eval.cvtop ty op va)
                | None -> None ) )
            | Naryop (ty, op, es) -> (
              let rec eval_all acc = function
                | [] -> Some (List.rev acc)
                | x :: xs -> (
                  match go x with
                  | Some v -> eval_all (v :: acc) xs
                  | None -> None )
              in
              match eval_all [] es with
              | Some vs -> Some (Eval.naryop ty op vs)
              | None -> None )
            | Extract (a, high, low) -> (
              match go a with
              | Some (Value.Bitv bv) ->
                Some (Value.Bitv (Bitvector.extract bv ~high ~low))
              | _ -> None )
            | Concat (a, b) -> (
              match (go a, go b) with
              | Some (Value.Bitv va), Some (Value.Bitv vb) ->
                Some (Value.Bitv (Bitvector.concat va vb))
              | _ -> None )
          with _ -> None
        in
        Hashtbl.replace memo h r;
        r
    in
    go e

  let satisfies_query (lookup : Symbol.t -> Value.t option)
    (query : Expr.Set.t) : bool =
    Expr.Set.for_all
      (fun e ->
        match eval_expr lookup e with Some Value.True -> true | _ -> false )
      query

  (* G2: Ring buffer of recent concrete SAT models *)
  let cex_ring_cap = 8

  let cex_ring : Smtml.Model.t option array = Array.make cex_ring_cap None

  let cex_pos = ref 0

  let cex_mutex = Mutex.create ()

  let record_model (m : Smtml.Model.t) =
    if Hashtbl.length m > 0 then
      Mutex.protect cex_mutex (fun () ->
        cex_ring.(!cex_pos) <- Some m;
        cex_pos := (!cex_pos + 1) mod cex_ring_cap )

  let try_cex_cache (query : Expr.Set.t) : bool =
    let syms = Expr.Set.get_symbols query in
    let snapshot =
      Mutex.protect cex_mutex (fun () -> Array.copy cex_ring)
    in
    let rec try_idx i =
      if i >= cex_ring_cap then false
      else
        let idx = (!cex_pos - 1 - i + (cex_ring_cap * 2)) mod cex_ring_cap in
        match snapshot.(idx) with
        | None -> try_idx (i + 1)
        | Some m ->
          let overlaps =
            match syms with
            | [] -> true
            | _ -> List.exists (fun s -> Hashtbl.mem m s) syms
          in
          if not overlaps then try_idx (i + 1)
          else
            let lookup s =
              match Smtml.Model.evaluate m s with
              | Some v -> Some v
              | None -> default_val_of_ty (Symbol.type_of s) 0
            in
            if satisfies_query lookup query then true else try_idx (i + 1)
    in
    try_idx 0

  (* Extract quick symbol -> literal hints from query equalities *)
  let extract_hints (query : Expr.Set.t) : (Symbol.t, Value.t) Hashtbl.t =
    let tbl = Hashtbl.create 16 in
    let add_eq e =
      match Expr.view e with
      | Relop (_, Eq, { node = Symbol s; _ }, { node = Val v; _ })
      | Relop (_, Eq, { node = Val v; _ }, { node = Symbol s; _ }) ->
        Hashtbl.replace tbl s v
      | _ -> ()
    in
    List.iter add_eq (flatten_set query);
    tbl

  (* Pick a value inside interval iv avoiding neq holes *)
  let pick_from_iv (iv : Interval_domain.iv) (variant : int) : Value.t =
    let w = iv.w in
    let pick_z =
      match variant with
      | 0 -> iv.u_lo
      | 1 -> iv.u_hi
      | 2 -> Z.div (Z.add iv.u_lo iv.u_hi) (Z.of_int 2)
      | k ->
        let span = Z.succ (Z.sub iv.u_hi iv.u_lo) in
        if Z.leq span Z.one then iv.u_lo
        else
          let step = Z.erem (Z.of_int (k * 2654435761)) span in
          Z.add iv.u_lo step
    in
    let rec avoid z tries =
      if tries <= 0 || not (Interval_domain.mem_z z iv.neq) then z
      else
        let next = if Z.lt z iv.u_hi then Z.succ z else iv.u_lo in
        avoid next (tries - 1)
    in
    Value.Bitv (Bitvector.make (avoid pick_z 8) w)

  let try_trivial_models ?(iv_env : Interval_domain.env option)
    (query : Expr.Set.t) : Smtml.Model.t option =
    let hints = extract_hints query in
    let syms = Expr.Set.get_symbols query in
    let mk_model lookup =
      let m = Hashtbl.create (max 4 (List.length syms)) in
      List.iter
        (fun s ->
          match lookup s with Some v -> Hashtbl.replace m s v | None -> () )
        syms;
      m
    in
    (* Candidate 0: hints + interval lower bound / zero *)
    let try_variant variant =
      let lookup s =
        match Hashtbl.find_opt hints s with
        | Some v when variant < 4 -> Some v
        | _ -> (
          match iv_env with
          | Some env -> (
            match
              Hashtbl.find_opt env.Interval_domain.map (Expr.hash (Expr.symbol s))
            with
            | Some iv -> Some (pick_from_iv iv variant)
            | None -> default_val_of_ty (Symbol.type_of s) variant )
          | None -> default_val_of_ty (Symbol.type_of s) variant )
      in
      if satisfies_query lookup query then Some (mk_model lookup) else None
    in
    let try_recent_perturbations () =
      match
        Mutex.protect cex_mutex (fun () ->
          let idx = (!cex_pos - 1 + cex_ring_cap) mod cex_ring_cap in
          cex_ring.(idx) )
      with
      | None -> None
      | Some m ->
        let deltas =
          [| 1; -1; 2; 4; 8; 16; 32; 64; 128; 256 |]
        in
        let rec try_sym = function
          | [] -> None
          | target_s :: rest -> (
            match Smtml.Model.evaluate m target_s with
            | Some (Value.Bitv bv) ->
              let w = Bitvector.numbits bv in
              let base = Bitvector.view bv in
              let rec try_d i =
                if i >= Array.length deltas then try_sym rest
                else
                  let d = deltas.(i) in
                  let v' =
                    if d < 0 then Value.Bitv (Bitvector.make (Z.pred base) w)
                    else Value.Bitv (Bitvector.make (Z.logxor base (Z.of_int d)) w)
                  in
                  let lookup s =
                    if Symbol.equal s target_s then Some v'
                    else
                      match Smtml.Model.evaluate m s with
                      | Some v -> Some v
                      | None -> default_val_of_ty (Symbol.type_of s) 0
                  in
                  if satisfies_query lookup query then Some (mk_model lookup)
                  else try_d (i + 1)
              in
              try_d 0
            | _ -> try_sym rest )
        in
        if List.length syms <= 4 then try_sym syms else None
    in
    let seeds = [ 0; 1; 2; 7; 42 ] in
    let rec loop = function
      | [] -> try_recent_perturbations ()
      | v :: vs -> (
        match try_variant v with
        | Some m -> Some m
        | None -> loop vs )
    in
    loop seeds
end

(* -------------------------------------------------------------------------- *)
(* S7: Proper 65536-entry Exact & Alpha SAT Caches                            *)
(* -------------------------------------------------------------------------- *)

module Query_cache = struct
  type sat_res = [ `Sat | `Unsat | `Unknown ]

  module FastSetKey = struct
    type t = Expr.Set.t

    let equal = Expr.Set.equal

    (* Tree-shape-independent hash over sorted hash-cons tags (fixes
       Smt.ml v0.32.0's Expr.Set.hash = Hashtbl.hash on AVL trees). *)
    let hash s = Expr.Set.fold (fun e h -> (h * 65599) + Expr.hash e) s 0
  end

  module FastTbl = Hashtbl.Make (FastSetKey)

  let stock_cache : sat_res Cache.Strong.t = Cache.Strong.create 64

  let max_entries = 65536

  let big_cache : sat_res FastTbl.t = FastTbl.create 4096

  let alpha_cache : sat_res FastTbl.t = FastTbl.create 4096

  let big_hits = Atomic.make 0

  let big_misses = Atomic.make 0

  let mutex = Mutex.create ()

  let fast_find tbl k =
    match FastTbl.find_opt tbl k with
    | Some _ as v ->
      Atomic.incr big_hits;
      v
    | None ->
      Atomic.incr big_misses;
      None

  let fast_store tbl k v =
    if FastTbl.length tbl >= max_entries then FastTbl.clear tbl;
    FastTbl.replace tbl k v

  let lookup_exact pc cond =
    if Config.opt_no_cache then None
    else if (not Config.opt_cache) && Config.opt_no_stock_cache then None
    else
      let query = Expr.Set.add cond pc in
      Mutex.protect mutex (fun () ->
        if Config.opt_cache then
          match fast_find big_cache query with
          | Some sat ->
            Stats.incr Stats.exact_cache_hits;
            Some sat
          | None -> (
            let neg_query = Expr.Set.add (negate_bool cond) pc in
            match FastTbl.find_opt big_cache neg_query with
            | Some `Unsat ->
              Stats.incr Stats.neg_unsat_hits;
              Some `Sat
            | None | Some _ -> None )
        else
          match Cache.Strong.find_opt stock_cache query with
          | Some sat ->
            Stats.incr Stats.exact_cache_hits;
            Some sat
          | None -> (
            let neg_query = Expr.Set.add (negate_bool cond) pc in
            match Cache.Strong.find_opt stock_cache neg_query with
            | Some `Unsat ->
              Stats.incr Stats.neg_unsat_hits;
              Some `Sat
            | None | Some _ -> None ) )

  let store_exact pc cond sat =
    if (not Config.opt_no_cache) && (Config.opt_cache || not Config.opt_no_stock_cache) then
      let query = Expr.Set.add cond pc in
      Mutex.protect mutex (fun () ->
        if Config.opt_cache then fast_store big_cache query sat
        else Cache.Strong.add stock_cache query sat )

  let lookup_alpha pc cond =
    if not Config.opt_alpha_cache then None
    else
      let query = Alpha.canonicalize_set (Expr.Set.add cond pc) in
      Mutex.protect mutex (fun () ->
        match FastTbl.find_opt alpha_cache query with
        | Some sat ->
          Stats.incr Stats.alpha_cache_hits;
          Some sat
        | None -> (
          let neg_query =
            Alpha.canonicalize_set (Expr.Set.add (negate_bool cond) pc)
          in
          match FastTbl.find_opt alpha_cache neg_query with
          | Some `Unsat ->
            Stats.incr Stats.neg_unsat_hits;
            Some `Sat
          | None | Some _ -> None ) )

  let store_alpha pc cond sat =
    if Config.opt_alpha_cache then
      let query = Alpha.canonicalize_set (Expr.Set.add cond pc) in
      Mutex.protect mutex (fun () -> fast_store alpha_cache query sat)

  let cache_stats () =
    Mutex.protect mutex (fun () ->
      if Config.opt_cache then (Atomic.get big_hits, Atomic.get big_misses)
      else if Config.opt_no_cache || Config.opt_no_stock_cache then (0, 0)
      else (Cache.Strong.hits stock_cache, Cache.Strong.misses stock_cache) )
end

(* SPDX-License-Identifier: AGPL-3.0-or-later *)
(* Copyright © 2021-2026 OCamlPro *)
(* Written by the Owi programmers *)

type 'a solver_module = (module Smtml.Solver_intf.S with type t = 'a)

type t = S : ('a solver_module * 'a) -> t [@@unboxed]

let instances = Atomic.make []

let add_solver solver =
  Multicore.atomic_modify (fun instances -> solver :: instances) instances

let fresh solver_ty () =
  let module Mapping = (val Smtml.Solver_dispatcher.mappings_of_solver solver_ty)
  in
  let module Mapping = Mapping.Fresh.Make () in
  let module Batch = Smtml.Solver.Batch (Mapping) in
  let solver_inst = Batch.create ~logic:QF_BVFP () in
  let solver = S ((module Batch), solver_inst) in
  if Log.is_bench_enabled () || Option.is_some Solver_opt.Config.stats_file then
    add_solver solver;
  solver

let solver_to_use = ref None

let dls_key =
  Domain.DLS.new_key (fun () ->
    let solver_to_use = !solver_to_use in
    match solver_to_use with
    | Some solver_to_use -> fresh solver_to_use ()
    | None -> assert false )

let[@inline] get_current () = Domain.DLS.get dls_key

let check pc condition =
  let open Solver_opt in
  Stats.incr Stats.check_sat_calls;
  Stats.maybe_periodic_flush ();
  let orig_cond = Smtml.Typed.Unsafe.unwrap condition in
  let store_all sat =
    Query_cache.store_exact pc orig_cond sat;
    Query_cache.store_alpha pc orig_cond sat;
    sat
  in
  (* 1. Trivially constant condition (gated behind OWI_OPT_TRIVIAL; absent in
     upstream Owi's Solver.check) *)
  match (Config.opt_trivial, Smtml.Expr.view orig_cond) with
  | true, Val True ->
    Stats.incr Stats.trivially_resolved;
    `Sat
  | true, Val False ->
    Stats.incr Stats.trivially_resolved;
    `Unsat
  | _ -> (
    (* 2. S7 Exact / stock 64-entry cache (and neg_query = Unsat => Sat) *)
    match Query_cache.lookup_exact pc orig_cond with
    | Some sat -> sat
    | None -> (
      (* 3. S9 Contextual simplification *)
      let after_ctx =
        if Config.opt_ctx_simp then
          match Ctx_simp.check pc orig_cond with
          | (`Sat | `Unsat) as r ->
            Stats.incr Stats.ctx_simp_resolved;
            `Done (store_all r)
          | `Simplified c' -> `Cont c'
        else `Cont orig_cond
      in
      match after_ctx with
      | `Done sat -> sat
      | `Cont cond1 -> (
        (* 4. S4b Equality union-find & substitution *)
        let after_eq =
          if Config.opt_eq then
            match Eq_domain.check pc cond1 with
            | (`Sat | `Unsat) as r ->
              Stats.incr Stats.eq_resolved;
              `Done (store_all r)
            | `Simplified c' -> `Cont c'
          else `Cont cond1
        in
        match after_eq with
        | `Done sat -> sat
        | `Cont cond2 -> (
          (* 5. S4c Pairwise disequality / distinct-bucket domain *)
          let after_ineq =
            if Config.opt_ineq then
              match Ineq_domain.check pc cond2 with
              | (`Sat | `Unsat) as r ->
                Stats.incr Stats.ineq_resolved;
                `Done (store_all r)
              | `Unknown -> `Cont
            else `Cont
          in
          match after_ineq with
          | `Done sat -> sat
          | `Cont -> (
            (* 6. S4a Sound fixed-width BV interval + hole domain *)
            let after_iv =
              if Config.opt_interval then
                match Interval_domain.check pc cond2 with
                | (`Sat | `Unsat) as r ->
                  Stats.incr Stats.interval_resolved;
                  `Done (store_all r)
                | `Unknown iv_env -> `Cont (Some iv_env)
              else `Cont None
            in
            match after_iv with
            | `Done sat -> sat
            | `Cont iv_env -> (
              (* 7. S4d Sound 3-valued bitmask Known-Bits domain *)
              let after_kb =
                if Config.opt_known_bits then
                  match Known_bits_domain.check pc cond2 with
                  | (`Sat | `Unsat) as r ->
                    Stats.incr Stats.known_bits_resolved;
                    `Done (store_all r)
                  | `Simplified c' -> `Cont c'
                else `Cont cond2
              in
              match after_kb with
              | `Done sat -> sat
              | `Cont cond3 -> (
                (* 8. S7 Alpha-renaming canonical query cache *)
                match Query_cache.lookup_alpha pc orig_cond with
                | Some sat ->
                  Query_cache.store_exact pc orig_cond sat;
                  sat
                | None -> (
                  let query = Smtml.Expr.Set.add cond3 pc in
                  (* 9. G2 Cex-cache concrete model evaluation *)
                  if Config.opt_cex_cache && Concrete_eval.try_cex_cache query
                  then begin
                    Stats.incr Stats.cex_cache_hits;
                    store_all `Sat
                  end
                  else
                    (* 10. S8 Trivial / interval-guided concrete model pre-check *)
                    let trivial_hit =
                      if Config.opt_trivial then
                        match Concrete_eval.try_trivial_models ?iv_env query with
                        | Some m ->
                          if Config.opt_cex_cache then
                            Concrete_eval.record_model m;
                          Stats.incr Stats.trivial_model_sat;
                          true
                        | None -> false
                      else false
                    in
                    if trivial_hit then store_all `Sat
                    else begin
                      (* 11. Real SMT solver call *)
                      let (S (solver_module, s)) = get_current () in
                      let module Solver = (val solver_module) in
                      Stats.incr Stats.smt_check_calls;
                      Stats.maybe_periodic_flush ~force_check_time:true ();
                      if Config.opt_reset then Solver.reset s;
                      let sat =
                        Stats.time_smt (fun () -> Solver.check_set s query)
                      in
                      ( match sat with
                      | `Sat when Config.opt_cex_cache -> (
                        let symbols = Smtml.Expr.Set.get_symbols query in
                        if List.length symbols <= 8 then
                          try
                            match
                              Stats.time_smt (fun () -> Solver.model ~symbols s)
                            with
                            | Some m -> Concrete_eval.record_model m
                            | None -> ()
                          with _ -> () )
                      | _ -> () );
                      store_all sat
                    end ) ) ) ) ) ) ) )

let model_of_path_condition ~path_condition : Smtml.Model.t Option.t =
  let exception Unknown in
  let (S (solver_module, s)) = get_current () in
  let module Solver = (val solver_module) in
  try
    let sub_conditions = Owi_path_condition.to_list path_condition in
    let models =
      List.map
        (fun pc ->
          Solver_opt.Stats.incr Solver_opt.Stats.smt_model_calls;
          Solver_opt.Stats.maybe_periodic_flush ~force_check_time:true ();
          if Solver_opt.Config.opt_reset then Solver.reset s;
          match
            Solver_opt.Stats.time_smt (fun () -> Solver.get_sat_model s pc)
          with
          | `Model model ->
            if Solver_opt.Config.opt_cex_cache then
              Solver_opt.Concrete_eval.record_model model;
            model
          | `Unknown ->
            (* it can happen if the solver is interrupted, otherwise it is an error, we raise, so the function can return an option that will be handled by the called *)
            raise Unknown
          | `Unsat ->
            (* it can not happen otherwise it means we reached an unreachable branch (or added garbage to the PC and did something wrong, who knows... :-) *)
            assert false )
        sub_conditions
    in
    (* We build the new complete model by merging all "sub models" *)
    let model = Hashtbl.create 64 in
    List.iter (Hashtbl.iter (Hashtbl.add model)) models;
    Some model
  with Unknown -> None

let model_of_set ~symbol_scopes ~set =
  let (S (solver_module, s)) = get_current () in
  let module Solver = (val solver_module) in
  let symbols = Symbol_scope.only_symbols symbol_scopes in
  Solver_opt.Stats.incr Solver_opt.Stats.smt_model_calls;
  Solver_opt.Stats.maybe_periodic_flush ~force_check_time:true ();
  if Solver_opt.Config.opt_reset then Solver.reset s;
  let res =
    Solver_opt.Stats.time_smt (fun () -> Solver.get_sat_model ~symbols s set)
  in
  ( match res with
  | `Model m when Solver_opt.Config.opt_cex_cache ->
    Solver_opt.Concrete_eval.record_model m
  | _ -> () );
  res

let empty_stats = Smtml.Statistics.Map.empty

let stats_are_empty = Smtml.Statistics.Map.is_empty

let interrupt_all () =
  let solvers = Atomic.get instances in
  List.iter
    (fun (S (solver_module, s)) ->
      let module Solver = (val solver_module) in
      Solver.interrupt s )
    solvers

let get_all_stats ~wait_for_all_domains =
  if not (Log.is_bench_enabled ()) then empty_stats
  else begin
    (* interrupt_all is unreliable but is a best effort to try to make sure we don't wait too long on really long requests.
       The reliable alternative would be to backup the statistics before each SMT request when in benchmark mode, but this would be too costly and lead to less accurate requests than random failures... *)
    interrupt_all ();
    if Log.is_debug_enabled () then
      (* we only do this in debug mode because otherwise it makes performances very bad *)
      wait_for_all_domains ();

    let solvers = Atomic.get instances in
    let stats =
      List.fold_left
        (fun stats_acc (S (solver_module, s)) ->
          let module Solver = (val solver_module) in
          let stats =
            try Solver.get_statistics s
            with Z3.Error _ ->
              Logs.warn (fun m ->
                m
                  "could not fetch the statistics of one solver because it was \
                   canceled, used empty stats instead" );
              empty_stats
          in
          Smtml.Statistics.merge stats stats_acc )
        empty_stats solvers
    in
    let hits, misses = Solver_opt.Query_cache.cache_stats () in
    let total = hits + misses in
    if total = 0 then stats
    else
      let hits_ratio =
        if hits = 0 then 0.
        else Float.of_int hits /. Float.of_int total *. 100.
      in
      Smtml.Statistics.Map.add "cache hits" (`Int hits) stats
      |> Smtml.Statistics.Map.add "cache misses" (`Int misses)
      |> Smtml.Statistics.Map.add "cache hits ratio" (`Float hits_ratio)
  end

let pp_stats = Smtml.Statistics.pp

let was_interrupted () =
  let (S (solver_module, s)) = get_current () in
  let module Solver = (val solver_module) in
  Solver.was_interrupted s

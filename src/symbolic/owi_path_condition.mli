(* SPDX-License-Identifier: AGPL-3.0-or-later *)
(* Copyright © 2021-2026 OCamlPro *)
(* Written by the Owi programmers *)

type t

val pp : t Fmt.t

val empty : t

(** Add a satisfiable condition to the path condition, preserving ground
    (0-symbol) non-literal constraints alongside the symbol union-find and known
    equalities. *)
val add_checked_sat_condition : Smtml.Typed.Bool.t -> t -> t

(** Get all slices related to [c] plus any ground constraints. [c] itself is not
    added to the result. *)
val slice_on_new_condition : Smtml.Typed.Bool.t -> t -> Smtml.Expr.Set.t

(** Get the slice for [sym] plus any ground constraints. *)
val slice_on_symbol : Smtml.Symbol.t -> t -> Smtml.Expr.Set.t

(** Get all independent constraint sets of the path condition, including any
    ground constraints. *)
val to_list : t -> Smtml.Expr.Set.t list

(** Return a map of known equalities from symbols to concrete values. *)
val get_known_equalities : t -> Smtml.Value.t Smtml.Symbol.Map.t

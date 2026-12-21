(* SPDX-License-Identifier: AGPL-3.0-or-later *)
(* Copyright © 2021-2026 OCamlPro *)
(* Written by the Owi programmers *)

module Union_find_impl = struct
  module type VariableType = sig
    type t

    val pp : t Fmt.t

    val equal : t -> t -> bool

    val compare : t -> t -> int
  end

  module type S = sig
    type 'a t

    type key

    val pp : 'a Fmt.t -> 'a t Fmt.t

    val empty : 'a t

    val add : merge:('a -> 'a -> 'a) -> key -> 'a -> 'a t -> 'a t

    val find_opt : key -> 'a t -> 'a option

    val find_and_remove_opt : key -> 'a t -> ('a * 'a t) option

    val union : merge:('a -> 'a -> 'a) -> key -> key -> 'a t -> 'a t

    val explode : 'a t -> 'a list
  end

  module Make (X : VariableType) : S with type key = X.t = struct
    module MX = Map.Make (X)
    module SX = Set.Make (X)

    type key = X.t

    type 'a node =
      { aliases : SX.t
      ; cardinal : int
      ; datum : 'a option
      }

    type 'a t =
      { canonical_elements : X.t MX.t
      ; node_of_canonicals : 'a node MX.t
      }

    let print_set ppf set =
      Fmt.pf ppf "@[<hov 1>{%a}@]"
        (Fmt.iter ~sep:(fun ppf () -> Fmt.pf ppf ",@") SX.iter X.pp)
        set

    let print_map pp ppf map =
      Fmt.pf ppf "@[<hov 1>{%a}@]"
        (Fmt.iter_bindings
           ~sep:(fun ppf () -> Fmt.pf ppf ",@ ")
           MX.iter
           (fun ppf (k, v) -> Fmt.pf ppf "@[<hov 1>(%a@ %a)@]" X.pp k pp v) )
        map

    let print_aliases ppf { aliases; _ } = print_set ppf aliases

    let print_datum pp ppf { datum; _ } =
      Fmt.option ~none:(fun ppf () -> Fmt.pf ppf "<default>") pp ppf datum

    let[@ocamlformat "disable"] pp pp ppf { node_of_canonicals; _ } =
      Fmt.pf ppf
        "@[<hov 1>(\
         @[<hov 1>(aliases_of_canonicals@ %a)@]@ \
         @[<hov 1>(payload_of_canonicals@ %a)@]\
         )@]"
        (print_map print_aliases) node_of_canonicals
        (print_map (print_datum pp)) node_of_canonicals

    let empty = { canonical_elements = MX.empty; node_of_canonicals = MX.empty }

    let find_canonical variable t =
      match MX.find_opt variable t.canonical_elements with
      | None -> variable
      | Some canonical -> canonical

    let add ~merge variable datum t =
      let variable = find_canonical variable t in
      let node_of_canonicals =
        MX.update variable
          (function
            | None ->
              Some { aliases = SX.empty; cardinal = 0; datum = Some datum }
            | Some node ->
              let datum =
                match node.datum with
                | None -> Some datum
                | Some existing_datum -> Some (merge datum existing_datum)
              in
              Some { node with datum } )
          t.node_of_canonicals
      in
      { t with node_of_canonicals }

    let find_node_opt canonical t = MX.find_opt canonical t.node_of_canonicals

    let find_node canonical t =
      match find_node_opt canonical t with
      | None -> { aliases = SX.empty; cardinal = 0; datum = None }
      | Some node -> node

    let find_opt variable t =
      Option.bind
        (find_node_opt (find_canonical variable t) t)
        (fun node -> node.datum)

    let find_and_remove_opt variable t =
      let canonical = find_canonical variable t in
      match find_node_opt canonical t with
      | None -> None
      | Some node -> (
        match node.datum with
        | None -> None
        | Some datum ->
          let node_of_canonicals = MX.remove canonical t.node_of_canonicals in
          let canonical_elements =
            MX.filter
              (fun _k v -> not (X.equal v canonical))
              t.canonical_elements
          in
          let t = { canonical_elements; node_of_canonicals } in
          Some (datum, t) )

    let set_canonical_element aliases canonical canonical_elements =
      SX.fold
        (fun alias canonical_elements ->
          MX.add alias canonical canonical_elements )
        aliases canonical_elements

    let union ~merge lhs rhs t =
      let lhs = find_canonical lhs t in
      let rhs = find_canonical rhs t in
      if X.equal lhs rhs then t
      else
        let lhs_node = find_node lhs t in
        let rhs_node = find_node rhs t in
        let demoted, canonical, canonical_elements =
          if lhs_node.cardinal < rhs_node.cardinal then
            ( lhs
            , rhs
            , set_canonical_element lhs_node.aliases rhs t.canonical_elements )
          else
            ( rhs
            , lhs
            , set_canonical_element rhs_node.aliases lhs t.canonical_elements )
        in
        let datum =
          match (lhs_node.datum, rhs_node.datum) with
          | None, None -> None
          | None, Some datum | Some datum, None -> Some datum
          | Some lhs_datum, Some rhs_datum -> Some (merge lhs_datum rhs_datum)
        in
        let node =
          { aliases =
              SX.add demoted (SX.union lhs_node.aliases rhs_node.aliases)
          ; cardinal = lhs_node.cardinal + rhs_node.cardinal + 1
          ; datum
          }
        in
        let canonical_elements = MX.add demoted canonical canonical_elements in
        let node_of_canonicals = MX.add canonical node t.node_of_canonicals in
        let node_of_canonicals = MX.remove demoted node_of_canonicals in
        { canonical_elements; node_of_canonicals }

    let explode { canonical_elements = _; node_of_canonicals } =
      MX.to_list node_of_canonicals
      |> List.map (fun (_k, v) ->
        match v.datum with None -> assert false | Some v -> v )
  end
end

module Union_find = struct
  include Union_find_impl.Make (Smtml.Symbol)

  type nonrec t = Smtml.Expr.Set.t t

  let pp : t Fmt.t = fun ppf union_find -> pp Smtml.Expr.Set.pp ppf union_find
end

module Equalities : sig
  type t = Smtml.Value.t Smtml.Symbol.Map.t

  val pp : t Fmt.t
end = struct
  type t = Smtml.Value.t Smtml.Symbol.Map.t

  let pp ppf v =
    Fmt.pf ppf "@[<hov 1>{%a}@]"
      (Fmt.iter_bindings
         ~sep:(fun ppf () -> Fmt.pf ppf ",@ ")
         Smtml.Symbol.Map.iter
         (fun ppf (k, v) ->
           Fmt.pf ppf "%a = %a" Smtml.Symbol.pp k Smtml.Value.pp v ) )
      v
end

type t =
  { union_find : Union_find.t
  ; equalities : Equalities.t
  ; ground : Smtml.Expr.Set.t
  }

let pp : t Fmt.t =
 fun ppf { union_find; equalities; ground } ->
  Fmt.pf ppf
    "union find:@\n  @[<v>%a@]@\nequalities:@\n  @[<v>%a@]@\nground:@\n  @[<v>%a@]@\n"
    Union_find.pp union_find Equalities.pp equalities Smtml.Expr.Set.pp ground

let empty : t =
  { union_find = Union_find.empty
  ; equalities = Smtml.Symbol.Map.empty
  ; ground = Smtml.Expr.Set.empty
  }

let env_flag ?(default = false) name =
  match Unix.getenv name with
  | exception Not_found -> default
  | "1" | "true" | "TRUE" | "yes" -> true
  | "0" | "false" | "FALSE" | "no" | "" -> false
  | _ -> default

let opt_raw = env_flag "OWI_OPT_RAW"

let opt_no_const_prop = env_flag ~default:opt_raw "OWI_OPT_NO_CONST_PROP"

let opt_no_coi = env_flag ~default:opt_raw "OWI_OPT_NO_COI"

let rec add_one_equality symbol value (pc : t) : t =
  let equalities = Smtml.Symbol.Map.add symbol value pc.equalities in
  match Union_find.find_and_remove_opt symbol pc.union_find with
  | Some (set, union_find) ->
    (* propagate back the equality in the union find *)
    let pc = { pc with union_find; equalities } in
    Smtml.Expr.Set.fold add_one_constraint set pc
  | None -> { pc with equalities }

and add_one_constraint (condition : Smtml.Expr.t) (pc : t) : t =
  (* we start by simplifying the constraint by substituting already known equalities *)
  let condition =
    if opt_no_const_prop then condition
    else Smtml.Expr.inline_symbol_values pc.equalities condition
  in
  let condition =
    if opt_raw then condition else Smtml.Expr.simplify condition
  in

  let pc, shortcut =
    if opt_no_const_prop then (pc, false)
    else
      match Smtml.Expr.view condition with
      (* if the condition is of the form e1 = e2 *)
      | Relop (_, Smtml.Ty.Relop.Eq, e1, e2) ->
        begin match (Smtml.Expr.view e1, Smtml.Expr.view e2) with
        (* it has the form: symbol = value *)
        | Smtml.Expr.Symbol symbol, Val value | Val value, Symbol symbol ->
          begin match Smtml.Symbol.Map.find_opt symbol pc.equalities with
          | None ->
            (* we don't have an equality for s=v so we add it *)
            (add_one_equality symbol value pc, true)
          | Some value' ->
            (* that would mean the PC is unsat which is illegal! *)
            assert (Smtml.Eval.relop symbol.ty Eq value value');
            (* we discovered an already known equality, nothing to do *)
            (pc, true)
          end
        | _ -> (pc, false)
        end
      | _ -> (pc, false)
  in

  if shortcut then pc
  else
    match Smtml.Expr.view condition with
    | Val True ->
      (* no need to change anything, the condition is a tautology *)
      pc
    | Val False ->
      (* the PC is unsat *)
      assert false
    | _ ->
      begin match Smtml.Expr.get_symbols [ condition ] with
      | hd :: tl ->
        (* We add the first symbol to the UF *)
        let union_find =
          let c = Smtml.Expr.Set.singleton condition in
          Union_find.add ~merge:Smtml.Expr.Set.union hd c pc.union_find
        in
        (* We union-ize all symbols together, starting with the first one that has already been added *)
        let union_find, _last_sym =
          List.fold_left
            (fun (union_find, last_sym) sym ->
              ( Union_find.union ~merge:Smtml.Expr.Set.union last_sym sym
                  union_find
              , sym ) )
            (union_find, hd) tl
        in
        { pc with union_find }
      | [] ->
        (* Ground (0-symbol) non-literal constraint: retain in [ground] so it
           stays sound in every slice and model query. *)
        { pc with ground = Smtml.Expr.Set.add condition pc.ground }
      end

let add_checked_sat_condition (condition : Smtml.Typed.Bool.t) (pc : t) : t =
  (* we start by splitting the condition ((P & Q) & R) into a set {P; Q; R} before adding each of P, Q and R into the UF data structure, this way we maximize the independence of the PC *)
  let splitted_condition =
    if opt_no_coi then
      Smtml.Expr.Set.singleton (Smtml.Typed.Unsafe.unwrap condition)
    else Smtml.Typed.Bool.split_conjunctions condition
  in
  Smtml.Expr.Set.fold add_one_constraint splitted_condition pc

let all_constraints_list (pc : t) =
  let uf = Union_find.explode pc.union_find in
  let uf = if Smtml.Expr.Set.is_empty pc.ground then uf else pc.ground :: uf in
  (* add equalities too *)
  Smtml.Symbol.Map.fold
    (fun symbol value acc ->
      let eq =
        Smtml.Expr.relop Smtml.Ty.Ty_bool Smtml.Ty.Relop.Eq
          (Smtml.Expr.symbol symbol) (Smtml.Expr.value value)
        |> Smtml.Expr.Set.singleton
      in
      eq :: acc )
    pc.equalities uf

let full_pc_set (pc : t) : Smtml.Expr.Set.t =
  List.fold_left Smtml.Expr.Set.union Smtml.Expr.Set.empty
    (all_constraints_list pc)

let to_list (pc : t) =
  if opt_no_coi then
    let all = full_pc_set pc in
    if Smtml.Expr.Set.is_empty all then [] else [ all ]
  else all_constraints_list pc

let slice_on_symbol_only (sym : Smtml.Symbol.t) (pc : t) : Smtml.Expr.Set.t =
  match Union_find.find_opt sym pc.union_find with
  | Some s -> s
  | None -> (
    match Smtml.Symbol.Map.find_opt sym pc.equalities with
    | Some value ->
      let eq =
        Smtml.Expr.relop Smtml.Ty.Ty_bool Smtml.Ty.Relop.Eq
          (Smtml.Expr.symbol sym) (Smtml.Expr.value value)
      in
      Smtml.Expr.Set.singleton eq
    | None -> Smtml.Expr.Set.empty )

let slice_on_symbol (sym : Smtml.Symbol.t) (pc : t) : Smtml.Expr.Set.t =
  if opt_no_coi then full_pc_set pc
  else
    let base = slice_on_symbol_only sym pc in
    if Smtml.Expr.Set.is_empty pc.ground then base
    else Smtml.Expr.Set.union base pc.ground

let slice_on_new_condition (c : Smtml.Typed.Bool.t) (pc : t) : Smtml.Expr.Set.t
    =
  if opt_no_coi then full_pc_set pc
  else
    let symbols = Smtml.Typed.get_symbols [ c ] in
    List.fold_left
      (fun set symbol ->
        let slice = slice_on_symbol_only symbol pc in
        Smtml.Expr.Set.union set slice )
      pc.ground symbols

let get_known_equalities (pc : t) : Smtml.Value.t Smtml.Symbol.Map.t =
  pc.equalities

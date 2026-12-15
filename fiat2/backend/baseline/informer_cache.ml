(* client-go's design (kubernetes/client-go @ 96596e7a): objects in a map by key, with an index from each
   namespace to the set of its objects' keys (tools/cache/thread_safe_store.go:257, index.go:85). A write
   replaces the object and moves its key between the index's sets only if its namespace changed, dropping a
   set that empties (thread_safe_store.go:175, :242). A read by namespace looks up each key of the namespace's
   set (:423, tools/cache/listers.go:70), and the quota controller counts a namespace's objects by listing
   them so (kubernetes/kubernetes staging/src/k8s.io/apiserver/pkg/quota/v1/generic/evaluator.go:185). *)

open Generated.Informer_cache_source
module M = Map.Make (String)
module S = Set.Make (String)

type row = string * string * string (* key, namespace, object *)
type state = { mutable items : row M.t; mutable index : S.t M.t }

let init () = { items = M.empty; index = M.empty }

let add_key s ns key =
  s.index <- M.add ns (S.add key (Option.value ~default:S.empty (M.find_opt ns s.index))) s.index

let delete_key s ns key =
  match M.find_opt ns s.index with
  | None -> ()
  | Some keys ->
      let keys = S.remove key keys in
      s.index <- (if S.is_empty keys then M.remove ns s.index else M.add ns keys s.index)

let by_index s ns =
  match M.find_opt ns s.index with None -> [] | Some keys -> S.fold (fun k l -> M.find k s.items :: l) keys []

let step s ((key, ns, obj, op) : query) (emit : answer -> unit) =
  match op with
  | "update" -> (
      let old = M.find_opt key s.items in
      s.items <- M.add key (key, ns, obj) s.items;
      match old with
      | Some (_, old_ns, _) when old_ns = ns -> ()
      | _ ->
          Option.iter (fun (_, old_ns, _) -> delete_key s old_ns key) old;
          add_key s ns key)
  | "delete" -> (
      match M.find_opt key s.items with
      | Some (_, old_ns, _) ->
          delete_key s old_ns key;
          s.items <- M.remove key s.items
      | None -> ())
  | "get" -> emit (0, M0.empty, M.find_opt key s.items)
  | "by_namespace" ->
      let incr = function None -> Some 1 | Some n -> Some (n + 1) in
      emit (0, List.fold_left (fun b r -> M0.update r incr b) M0.empty (by_index s ns), None)
  | "count" -> emit (List.length (by_index s ns), M0.empty, None)
  | _ -> ()

(* PostgreSQL's design for trigram search (pg_trgm's trgm_gin.c), which Wagtail's database search can set up
   (wagtail/modelsearch @ 1.3.2, management/commands/enable_trigram.py:54): the entries by id, under their
   unique key, and a GIN index on the title, from each trigram of each padded word to the ids of the entries
   with it. A save replaces the entry and its postings, and a removal drops them. A search looks up the
   postings of the query's trigrams, counts how many each id is in, keeps the ids in at least the threshold's
   share of them, as GIN's consistent function does for word similarity (trgm_gin.c:190), and rechecks those
   entries. Wagtail's own fuzzy query compares word_similarity with the threshold
   (backends/database/postgres/postgres.py:775), which PostgreSQL cannot answer from the index, and indexes
   the body too; here the search probes the index, as pg_trgm's word-similarity operator does. The similarity
   is the program's, by whole words. *)

open Generated.Fuzzy_search_source
module M = Map.Make (String)

type state = { mutable entries : string M.t; mutable gin : S1.t M.t (* trigram to ids *) }

let init () = { entries = M.empty; gin = M.empty }
let pad w = "  " ^ w ^ " "
let trigram_set s = S1.of_list (Rt.trigrams (pad s))

let title_trigrams title =
  List.fold_left (fun ts w -> S1.union ts (trigram_set w)) S1.empty (Rt.words " " title)

let postings s f id title =
  S1.iter
    (fun g ->
      let ids = f id (Option.value ~default:S1.empty (M.find_opt g s.gin)) in
      s.gin <- (if S1.is_empty ids then M.remove g s.gin else M.add g ids s.gin))
    (title_trigrams title)

let unpost s id = Option.iter (postings s S1.remove id) (M.find_opt id s.entries)

let similar qs title =
  let qn = S1.cardinal qs in
  List.exists
    (fun w ->
      let ws = trigram_set w in
      let shared = S1.cardinal (S1.inter qs ws) in
      not (shared * 10 < 3 * (qn + S1.cardinal ws - shared)))
    (Rt.words " " title)

let step s ((id, op, qtext, title) : query) (emit : answer -> unit) =
  match op with
  | "save" ->
      unpost s id;
      s.entries <- M.add id title s.entries;
      postings s S1.add id title
  | "remove" ->
      unpost s id;
      s.entries <- M.remove id s.entries
  | "search" ->
      let qs = trigram_set qtext in
      let counts =
        S1.fold
          (fun g counts ->
            S1.fold
              (fun i counts -> M.update i (fun c -> Some (1 + Option.value ~default:0 c)) counts)
              (Option.value ~default:S1.empty (M.find_opt g s.gin))
              counts)
          qs M.empty
      in
      emit
        (M.fold
           (fun i c found ->
             if c * 10 < 3 * S1.cardinal qs then found
             else
               let t = M.find i s.entries in
               if similar qs t then S0.add (i, t) found else found)
           counts S0.empty)
  | _ -> ()

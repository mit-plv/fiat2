(* Random FuzzySearch workloads, shaped like a site's search index: n entries saved first, then m operations
   drawn from a mix. Titles are two to six words of a vocabulary of vocab random words; a search is for one
   word, misspelled by an edit or two in about two thirds of searches, and a fraction miss of searches is for a
   word not in the vocabulary. A save gives a new entry, or a fraction resave of the time a new title to a present one. *)

type query = Generated.Fuzzy_search_source.query

(* Relative weights of the operations. Saves and removes are balanced, counting resaves and misses, to keep the
   table at n. *)
type mix = { search : int; save : int; remove : int }

(* Visitors searching *)
let read_heavy = { search = 800; save = 112; remove = 88 }

(* Editors publishing and unpublishing *)
let write_heavy = { search = 200; save = 450; remove = 350 }

(* The mix at read share r (see Ratio): reads search; writes save, remove *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:[ (read_heavy.search, write_heavy.search) ]
      ~writes:[ (read_heavy.save, write_heavy.save); (read_heavy.remove, write_heavy.remove) ]
  with
  | [ search ], [ save; remove ] -> { search; save; remove }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  vocab : int;  (** the number of distinct words in titles *)
  miss : float;  (** the fraction of searches for a word in no title, and of removes of an absent entry *)
  resave : float;  (** the fraction of saves retitling a present entry *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; vocab = 1000; miss = 0.1; resave = 0.3 }

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let letter () = Char.chr (Char.code 'a' + Random.State.int rs 26) in
  let word () = String.init (4 + Random.State.int rs 6) (fun _ -> letter ()) in
  let vocab = Array.init (max 1 p.vocab) (fun _ -> word ()) in
  (* Words apart by a space, now and then by two, as typed *)
  let title () =
    let words =
      List.init (2 + Random.State.int rs 5) (fun _ -> vocab.(Random.State.int rs (Array.length vocab)))
    in
    String.concat ""
      (List.mapi (fun i w -> (if i > 0 then if chance 0.1 then "  " else " " else "") ^ w) words)
    ^ if chance 0.1 then " " else ""
  in
  (* One substitution, insertion or deletion *)
  let misspell w =
    let i = Random.State.int rs (String.length w) in
    match Random.State.int rs 3 with
    | 0 -> String.mapi (fun j c -> if j = i then letter () else c) w
    | 1 -> String.sub w 0 i ^ String.make 1 (letter ()) ^ String.sub w i (String.length w - i)
    | _ -> String.sub w 0 i ^ String.sub w (i + 1) (String.length w - i - 1)
  in
  let live = Pool.create Fun.id and gone = Pool.create Fun.id in
  let fresh = ref 0 in
  let q ?(id = "") ?(qtext = "") ?(title = "") op : query = (id, op, qtext, title) in
  let new_id () =
    incr fresh;
    Printf.sprintf "page-%d" !fresh
  in
  let save () =
    let id = match Pool.choose rs live with Some i when chance p.resave -> i | _ -> new_id () in
    if not (Pool.mem live id) then Pool.add live id;
    q ~id ~title:(title ()) "save"
  in
  let remove () =
    let id =
      match Pool.choose rs live with
      | Some i when not (chance p.miss) -> i
      | _ -> ( match Pool.choose rs gone with Some i -> i | None -> new_id ())
    in
    if Pool.mem live id then begin
      ignore (Pool.remove live id);
      Pool.add gone id
    end;
    q ~id "remove"
  in
  let search () =
    let w = if chance p.miss then word () else vocab.(Random.State.int rs (Array.length vocab)) in
    let w = if chance 0.5 then misspell w else w in
    q ~qtext:(if chance 0.3 then misspell w else w) "search"
  in
  let ops = [ (p.mix.search, search); (p.mix.save, save); (p.mix.remove, remove) ] in
  let total = List.fold_left (fun s (w, _) -> s + w) 0 ops in
  let pick () =
    let rec go k = function
      | [ (_, f) ] -> f
      | (w, f) :: l -> if k < w then f else go (k - w) l
      | [] -> assert false
    in
    go (Random.State.int rs total) ops ()
  in
  let setup =
    List.init p.n (fun _ ->
        let id = new_id () in
        Pool.add live id;
        q ~id ~title:(title ()) "save")
  in
  (setup, List.init p.m (fun _ -> pick ()))

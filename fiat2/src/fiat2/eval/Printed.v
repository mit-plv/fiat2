Require Import fiat2.Language fiat2.eval.Print.
Require fiat2.eval.InFlightRequests fiat2.eval.WindowStore fiat2.eval.InformerCache fiat2.eval.ProviderRegistry
  fiat2.eval.AreaRegistry fiat2.eval.DelayingQueue fiat2.eval.MarkerGrid fiat2.eval.FuzzySearch fiat2.eval.UserSearch
  fiat2.eval.EntityRegistry.
From Stdlib Require Import String List Ascii.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* The examples' sources and targets as printed, with the abbreviations of the renderings above them *)

Definition idxs (tbl pre : string) (k : nat) : list abbrev :=
  List.map (fun i => let d := String (ascii_of_nat (48 + i)) EmptyString in
                     ((pre ++ d)%string, None, EAccess (EAccess (ELoc tbl) "idx") ("idx" ++ d)%string)) (seq 0 k).

Module InFlight.
  Import InFlightRequests.
  Definition ab : list abbrev := (idxs "requests" "idx" 5 ++ [("sent", None, row_of_query); ("of_node", None, node_rows); ("bucket", None, bucket);
                                                                  ("of_node", None, of_node); ("no_requests", None, no_requests);
                                                                  ("expired", None, expired)])%list.
  Example printed_source : print_scommand ab source =
"table requests : list {deadline: int, id: int, node: string} where unique(id) in
for q in queries:
  switch q.op:
    'add': requests := sent :: requests
    'complete_next':
      if len(of_node) == 0 then out <~ {cleared: [], completed: none, count: 0, error: no_requests, last: none, nodes: ∅, sendable: false}
      else
        for o in list(fold(of_node, none, (found, r) -> some(found ?? r))):
          out <~ {cleared: [], completed: some(o), count: 0, error: none, last: none, nodes: ∅, sendable: false};
          requests := [r | r <- requests, r.id != o.id]
    'complete_last_sent':
      if len(of_node) == 0 then out <~ {cleared: [], completed: none, count: 0, error: no_requests, last: none, nodes: ∅, sendable: false}
      else
        for o in list(fold(of_node, none, (found, r) -> some(r))):
          out <~ {cleared: [], completed: some(o), count: 0, error: none, last: none, nodes: ∅, sendable: false};
          requests := [r | r <- requests, r.id != o.id]
    'last_sent':
      if len(of_node) == 0 then out <~ {cleared: [], completed: none, count: 0, error: no_requests, last: none, nodes: ∅, sendable: false}
      else out <~ {cleared: [], completed: none, count: 0, error: none, last: fold(of_node, none, (found, r) -> some(r)), nodes: ∅, sendable: false}
    'clear_all':
      out <~ {cleared: fold(of_node, [], (acc, r) -> acc ++ [r]), completed: none, count: 0, error: none, last: none, nodes: ∅, sendable: false};
      requests := [r | r <- requests, r.node != q.node]
    'count_node': out <~ {cleared: [], completed: none, count: len(of_node), error: none, last: none, nodes: ∅, sendable: false}
    'count': out <~ {cleared: [], completed: none, count: len(requests), error: none, last: none, nodes: ∅, sendable: false}
    'can_send_more': out <~ {cleared: [], completed: none, count: 0, error: none, last: none, nodes: ∅, sendable: len(of_node) < 5}
    'timed_out': out <~ {cleared: [], completed: none, count: 0, error: none, last: none, nodes: set([r.node | r <- requests, r.deadline < q.now]), sendable: false}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut requests = {idx0 = unique_index(id), idx1 = list_index(node), idx2 = count_index(node), idx3 = count_index(), idx4 = range_index(deadline)} in
for q in queries:
  switch q.op:
    'add':
      if bag(idx0[q.id]) == {||} then
        idx0, idx1, idx2, idx3, idx4 :=
          idx0[q.id := sent],
          idx1[q.node ::= sent],
          idx2[q.node += 1],
          idx3[{} += 1],
          idx4[sent.deadline += {|sent|}]
    'complete_next':
      if of_node == 0 then out <~ {cleared: [], completed: none, count: 0, error: no_requests, last: none, nodes: ∅, sendable: false}
      else
        for o in list(fold(bucket, none, (found, r) -> some(found ?? r))):
          out <~ {cleared: [], completed: some(o), count: 0, error: none, last: none, nodes: ∅, sendable: false};
          let _found' = idx0[o.id] in
          idx0, idx1, idx2, idx3, idx4 :=
            idx0 - o.id,
            match _found' with none -> idx1 | some _tup -> idx1[_tup.node -= [_tup]],
            match _found' with none -> idx2 | some _r -> idx2[_r.node -= 1],
            idx3[{} -= count(bag(_found'))],
            match _found' with none -> idx4 | some _tup -> idx4[_tup.deadline -= {|_tup|}]
    'complete_last_sent':
      if of_node == 0 then out <~ {cleared: [], completed: none, count: 0, error: no_requests, last: none, nodes: ∅, sendable: false}
      else
        for o in list(fold(bucket, none, (found, r) -> some(r))):
          out <~ {cleared: [], completed: some(o), count: 0, error: none, last: none, nodes: ∅, sendable: false};
          let _found' = idx0[o.id] in
          idx0, idx1, idx2, idx3, idx4 :=
            idx0 - o.id,
            match _found' with none -> idx1 | some _tup -> idx1[_tup.node -= [_tup]],
            match _found' with none -> idx2 | some _r -> idx2[_r.node -= 1],
            idx3[{} -= count(bag(_found'))],
            match _found' with none -> idx4 | some _tup -> idx4[_tup.deadline -= {|_tup|}]
    'last_sent':
      if of_node == 0 then out <~ {cleared: [], completed: none, count: 0, error: no_requests, last: none, nodes: ∅, sendable: false}
      else out <~ {cleared: [], completed: none, count: 0, error: none, last: fold(bucket, none, (found, r) -> some(r)), nodes: ∅, sendable: false}
    'clear_all':
      out <~ {cleared: fold(bucket, [], (acc, r) -> acc ++ [r]), completed: none, count: 0, error: none, last: none, nodes: ∅, sendable: false};
      let _found' = idx1[q.node] in
      idx0, idx1, idx2, idx3, idx4 :=
        fold(_found' ?? [], idx0, (_acc, _tup) -> _acc - _tup.id),
        idx1 - q.node,
        idx2 - q.node,
        match idx3[{}] with none -> idx3 | some _n -> let _found = idx2[q.node] in if _n == (_found ?? 0) then idx3 - {} else idx3[{} := _n - (_found ?? 0)],
        fold(_found' ?? [], idx4, (_acc, _tup) -> _acc[_tup.deadline -= {|_tup|}])
    'count_node': out <~ {cleared: [], completed: none, count: of_node, error: none, last: none, nodes: ∅, sendable: false}
    'count': out <~ {cleared: [], completed: none, count: idx3[{}] ?? 0, error: none, last: none, nodes: ∅, sendable: false}
    'can_send_more': out <~ {cleared: [], completed: none, count: 0, error: none, last: none, nodes: ∅, sendable: of_node < 5}
    'timed_out': out <~ {cleared: [], completed: none, count: 0, error: none, last: none, nodes: { r.node | r <- set(expired) }, sendable: false}".
  Proof. vm_compute. reflexivity. Qed.
End InFlight.

Module Window.
  Import WindowStore.
  Definition ab : list abbrev := (idxs "windows" "idx" 1)%list.
  Example printed_source : print_scommand ab source =
"table windows : list {key: string, start: int, value: string} in
for q in queries:
  switch q.op:
    'put': windows := q{key, start, value} :: windows
    'fetch_all': out <~ [p.v | p <- sort([{k: w.start, v: w} | w <- windows, !(w.start < q.from) && w.start < q.until])]
    'fetch': out <~ [p.v | p <- sort([{k: w.start, v: w} | w <- windows, (!(w.start < q.from) && w.start < q.until) && w.key == q.key])]
    'expire': windows := [w | w <- windows, !(w.start < q.min_live)]".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut windows = {idx0 = nested_index(start, key)} in
for q in queries:
  switch q.op:
    'put': idx0 := idx0[q.start := let _in = idx0[q.start] ?? {:} in _in[q.key += {|q{key, start, value}|}]]
    'fetch_all': out <~ [p.v | p <- list({| {k: w.start, v: w} | w <- {| _b' | _d <- values(idx0[q.from .. q.until)), _b <- values(_d), _b' <- _b |} |})]
    'fetch': out <~ [p.v | p <- list({| {k: w.start, v: w} | w <- {| _d' | _d <- values(idx0[q.from .. q.until)), _d' <- _d[q.key] ?? {||} |} |})]
    'expire': idx0 := idx0[q.min_live ..)".
  Proof. vm_compute. reflexivity. Qed.
End Window.

Module Informer.
  Import InformerCache.
  Definition ab : list abbrev :=
    (idxs "items" "idx" 3 ++ [("removed", None, removed_ns); ("uncounted", None, removed_count);
                              ("of_namespace", None, by_attr "namespace" (field "namespace"))])%list.
  Example printed_source : print_scommand ab source =
"table items : list {key: string, namespace: string, object: string} where unique(key) in
for q in queries:
  switch q.op:
    'update': items := q{key, namespace, object} :: [o | o <- items, o.key != q.key]
    'delete': items := [o | o <- items, o.key != q.key]
    'get': out <~ {count: 0, listed: {||}, row: fold([o | o <- items, o.key == q.key], none, (found, o) -> some(o))}
    'by_namespace': out <~ {count: 0, listed: bag(of_namespace), row: none}
    'count': out <~ {count: len(of_namespace), listed: {||}, row: none}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut items = {idx0 = unique_index(key), idx1 = bag_index(namespace), idx2 = count_index(namespace)} in
for q in queries:
  switch q.op:
    'update':
      let _found = idx0[q.key] in
      idx0, idx1, idx2 :=
        idx0[q.key := q{key, namespace, object}],
        let _acc = match _found with none -> idx1 | some _tup -> idx1[_tup.namespace -= {|_tup|}] in _acc[q.namespace += {|q{key, namespace, object}|}],
        let _acc = match _found with none -> idx2 | some _r -> idx2[_r.namespace -= 1] in _acc[q.namespace += 1]
    'delete':
      let _found = idx0[q.key] in
      idx0, idx1, idx2 :=
        idx0 - q.key,
        match _found with none -> idx1 | some _tup -> idx1[_tup.namespace -= {|_tup|}],
        match _found with none -> idx2 | some _r -> idx2[_r.namespace -= 1]
    'get': out <~ {count: 0, listed: {||}, row: idx0[q.key]}
    'by_namespace': out <~ {count: 0, listed: idx1[q.namespace] ?? {||}, row: none}
    'count': out <~ {count: idx2[q.namespace] ?? 0, listed: {||}, row: none}".
  Proof. vm_compute. reflexivity. Qed.
End Informer.

Module Provider.
  Import ProviderRegistry.
  Definition ab : list abbrev := (idxs "providers" "idx" 2 ++ [("renamed", Some "p", renamed_row); ("alias_taken", None, alias_taken);
                                                                    ("alias_taken", None, alias_taken_t)])%list.
  Example printed_source : print_scommand ab source =
"table providers : list {alias: string, id: string, name: string} where unique(id), unique(alias) in
for q in queries:
  switch q.op:
    'add':
      providers := q{alias, id, name} :: providers
      otherwise
        if alias_taken then out <~ {error: some('A Required Action Provider with given alias already exists.'), row: none}
        else out <~ {error: some('Duplicate resource error'), row: none}
    'rename': providers := [if p.id == q.id then renamed(p) else p | p <- providers]
    'remove': providers := [p | p <- providers, p.id != q.id]
    'by_id': out <~ {error: none, row: fold([p | p <- providers, p.id == q.id], none, (found, p) -> some(p))}
    'by_alias': out <~ {error: none, row: fold([p | p <- providers, p.alias == q.alias], none, (found, p) -> some(p))}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut providers = {idx0 = unique_index(id), idx1 = unique_index(alias)} in
for q in queries:
  switch q.op:
    'add':
      if bag(idx0[q.id]) == {||} && bag(idx1[q.alias]) == {||} then
        idx0, idx1 :=
          idx0[q.id := q{alias, id, name}],
          idx1[q.alias := q{alias, id, name}]
      else
        if alias_taken then out <~ {error: some('A Required Action Provider with given alias already exists.'), row: none}
        else out <~ {error: some('Duplicate resource error'), row: none}
    'rename':
      if {| _pk_scan | p <- bag(idx0[q.id]), _pk_scan <- bag(idx1[q.alias]), _pk_scan.id != q.id |} == {||} then
        let _found = idx0[q.id] in
        idx0, idx1 :=
          match _found with none -> idx0 | some _r -> idx0[_r.id := renamed(_r)],
          match _found with none -> idx1 | some _r -> (idx1 - _r.alias)[q.alias := renamed(_r)]
    'remove':
      idx0, idx1 :=
        idx0 - q.id,
        match idx0[q.id] with none -> idx1 | some _r -> idx1 - _r.alias
    'by_id': out <~ {error: none, row: idx0[q.id]}
    'by_alias': out <~ {error: none, row: idx1[q.alias]}".
  Proof. vm_compute. reflexivity. Qed.
End Provider.

Module Area.
  Import AreaRegistry.
  Definition ab : list abbrev := (idxs "areas" "idx" 3 ++ [("renamed", Some "a", renamed); ("cleared", Some "a", cleared);
                                            ("on_floor", None, ESort LikeBag on_floor);
                                            ("name_taken", None, name_taken holder); ("name_taken", None, name_taken holder_t);
                                            ("name_in_use", None, name_in_use holder); ("name_in_use", None, name_in_use holder_t)])%list.
  Example printed_source : print_scommand ab source =
"table areas : list {floor: option string, id: string, name: string} where unique(id), unique(name) in
for q in queries:
  switch q.op:
    'create':
      areas := q{floor, id, name} :: areas
      otherwise if name_taken then out <~ {error: some(name_in_use), ids: ∅, row: none}
    'delete': areas := [a | a <- areas, a.id != q.id]
    'update':
      areas := [if a.id == q.id then renamed(a) else a | a <- areas]
      otherwise out <~ {error: some(name_in_use), ids: ∅, row: none}
    'floor_removed': areas := [if a.floor == q.floor then {floor: none, id: a.id, name: a.name} else a | a <- areas]
    'by_id': out <~ {error: none, ids: ∅, row: fold([a | a <- areas, a.id == q.id], none, (found, a) -> some(a))}
    'by_name': out <~ {error: none, ids: ∅, row: fold([a | a <- areas, a.name == q.name], none, (found, a) -> some(a))}
    'by_floor': out <~ {error: none, ids: set([a.id | a <- areas, a.floor == q.floor]), row: none}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut areas = {idx0 = unique_index(id), idx1 = unique_index(name), idx2 = bag_index(floor)} in
for q in queries:
  switch q.op:
    'create':
      if bag(idx0[q.id]) == {||} && bag(idx1[q.name]) == {||} then
        idx0, idx1, idx2 :=
          idx0[q.id := q{floor, id, name}],
          idx1[q.name := q{floor, id, name}],
          idx2[q.floor += {|q{floor, id, name}|}]
      else if name_taken then out <~ {error: some(name_in_use), ids: ∅, row: none}
    'delete':
      let _found = idx0[q.id] in
      idx0, idx1, idx2 :=
        idx0 - q.id,
        match _found with none -> idx1 | some _r -> idx1 - _r.name,
        match _found with none -> idx2 | some _tup -> idx2[_tup.floor -= {|_tup|}]
    'update':
      if {| _pk_scan | a <- bag(idx0[q.id]), _pk_scan <- bag(idx1[q.name]), _pk_scan.id != q.id |} == {||} then
        let _found = idx0[q.id] in
        idx0, idx1, idx2 :=
          match _found with none -> idx0 | some _r -> idx0[_r.id := renamed(_r)],
          match _found with none -> idx1 | some _r -> (idx1 - _r.name)[q.name := renamed(_r)],
          match _found with none -> idx2 | some _tup -> idx2[_tup.floor -= {|_tup|}][q.floor += {|renamed(_tup)|}]
      else out <~ {error: some(name_in_use), ids: ∅, row: none}
    'floor_removed':
      let _found = idx2[q.floor] in
      idx0, idx1, idx2 :=
        fold(list(_found ?? {||}), idx0, (_acc, _tup) -> _acc[_tup.id := cleared(_tup)]),
        fold(list(_found ?? {||}), idx1, (_acc, _tup) -> _acc[_tup.name := cleared(_tup)]),
        fold(list(_found ?? {||}), idx2, (_acc, _tup) -> _acc[_tup.floor -= {|_tup|}][none += {|cleared(_tup)|}])
    'by_id': out <~ {error: none, ids: ∅, row: idx0[q.id]}
    'by_name': out <~ {error: none, ids: ∅, row: idx1[q.name]}
    'by_floor': out <~ {error: none, ids: { a.id | a <- set(idx2[q.floor] ?? {||}) }, row: none}".
  Proof. vm_compute. reflexivity. Qed.
End Area.

Module Delaying.
  Import DelayingQueue.
  Definition ab : list abbrev := (idxs "waiting" "idx" 3 ++ [("r", None, row_of_query); ("least([w.ready_at | w <- waiting])", None, next); ("sooner", Some "w", sooner_row); ("some_ready", None, some_ready); ("ready_rows", None, ready_rows None); ("ready_rows", None, ready_rows row_t)])%list.
  Example printed_source : print_scommand ab source =
"table waiting : list {data: string, ready_at: int} where unique(data) in
for q in queries:
  switch q.op:
    'add_after':
      if q.delay < 1 then out <~ {next: least([w.ready_at | w <- waiting]), ready: [r]}
      else
        waiting := [if w.data == q.data then sooner(w) else w | w <- waiting];
        waiting := r :: waiting
    'tick':
      let ready = [p.v | p <- sort([{k: w.ready_at, v: w} | w <- waiting, w.ready_at < q.now + 1])] in
      waiting := [w | w <- waiting, !(w.ready_at < q.now + 1)];
      out <~ {next: least([w.ready_at | w <- waiting]), ready: ready}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut waiting = {idx0 = unique_index(data), idx1 = range_index(ready_at), idx2 = min({ _tup.ready_at | _tup <- ∅ })} in
for q in queries:
  switch q.op:
    'add_after':
      if q.delay < 1 then out <~ {next: idx2, ready: [r]}
      else
        let _found = idx0[q.data] in
        idx0, idx1, idx2 :=
          match _found with none -> idx0 | some _r -> idx0[_r.data := sooner(_r)],
          match _found with none -> idx1 | some _tup -> idx1[_tup.ready_at -= {|_tup|}][sooner(_tup).ready_at += {|sooner(_tup)|}],
          minkey(match _found with none -> idx1 | some _tup -> idx1[_tup.ready_at -= {|_tup|}][sooner(_tup).ready_at += {|sooner(_tup)|}]);
        if bag(idx0[q.data]) == {||} then
          idx0, idx1, idx2 :=
            idx0[q.data := r],
            idx1[r.ready_at += {|r|}],
            let _new = r.ready_at in match idx2 with none -> some(_new) | some _m -> if _new < _m then some(_new) else some(_m)
    'tick':
      let ready = [p.v | p <- list({| {k: w.ready_at, v: w} | w <- ready_rows |})] in
      if some_ready then
        idx0, idx1, idx2 :=
          fold(list(ready_rows), idx0, (_acc, _tup) -> _acc - _tup.data),
          idx1[q.now + 1 ..),
          minkey(idx1[q.now + 1 ..));
      out <~ {next: idx2, ready: ready}".
  Proof. vm_compute. reflexivity. Qed.
End Delaying.

Module Marker.
  Import MarkerGrid.
  Definition ab : list abbrev := (idxs "markers" "idx" 2 ++ [("dist", Some "m", dist "m"); ("moved", Some "m", moved);
                                              ("cell", Some "_tup", cell_key); ("cells", None, fiat2.index.GridIndex.near_cells)])%list.
  Example printed_source : print_scommand ab source =
"table markers : list {id: int, x: int, y: int} where unique(id) in
for q in queries:
  switch q.op:
    'add': markers := q{id, x, y} :: markers
    'remove': markers := [m | m <- markers, m.id != q.id]
    'move': markers := [if m.id == q.id then moved(m) else m | m <- markers]
    'near':
      let near = bag([m | m <- markers, !(80^2 < dist(m))]) in
      let d = min(set({| dist(m) | m <- near |})) in
      out <~ {| m | m <- near, some(dist(m)) == d |}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut markers = {idx0 = unique_index(id), idx1 = grid_index(x, y, 160)} in
for q in queries:
  switch q.op:
    'add':
      if bag(idx0[q.id]) == {||} then
        idx0, idx1 :=
          idx0[q.id := q{id, x, y}],
          idx1[{cx: q.x / 160, cy: q.y / 160} += {|q{id, x, y}|}]
    'remove':
      idx0, idx1 :=
        idx0 - q.id,
        match idx0[q.id] with none -> idx1 | some _tup -> idx1[cell(_tup) -= {|_tup|}]
    'move':
      let _found = idx0[q.id] in
      idx0, idx1 :=
        match _found with none -> idx0 | some _r -> idx0[_r.id := moved(_r)],
        match _found with none -> idx1 | some _tup -> idx1[cell(_tup) -= {|_tup|}][{cx: q.x / 160, cy: q.y / 160} += {|moved(_tup)|}]
    'near':
      let near = let _gx = (q.x - 80) / 160 in let _gy = (q.y - 80) / 160 in {| m | m <- {| _c' | _c <- cells, _c' <- idx1[_c] ?? {||} |}, !(80^2 < dist(m)) |} in
      let d = min(set({| dist(m) | m <- near |})) in
      out <~ {| m | m <- near, some(dist(m)) == d |}".
  Proof. vm_compute. reflexivity. Qed.
End Marker.

Module Fuzzy.
  Import FuzzySearch.
  Definition ab : list abbrev := (idxs "entries" "idx" 2 ++ [("similar(e.title, q.qtext)", None, similar); ("untitled", None, untitled);
                                               ("shared(_qs, idx1)", None, fiat2.index.TrigramIndex.counts (EVar "_qs") (idx_at "idx1") (fiat2.index.TrigramIndex.counts_ann "id" row_t))])%list.
  Example printed_source : print_scommand ab source =
"table entries : list {id: string, title: string} where unique(id) in
for q in queries:
  switch q.op:
    'save': entries := q{id, title} :: [e | e <- entries, e.id != q.id]
    'remove': entries := [e | e <- entries, e.id != q.id]
    'search': out <~ set([e | e <- entries, similar(e.title, q.qtext)])".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut entries = {idx0 = unique_index(id), idx1 = tri_index(title, id, ' ')} in
for q in queries:
  switch q.op:
    'save':
      idx0, idx1 :=
        idx0[q.id := q{id, title}],
        fold(words(' ', q.title), untitled, (_wacc, _w) -> fold(trigrams(pad(_w)), _wacc, (_gacc, _g) -> _gacc[_g += {q.id}]))
    'remove':
      idx0, idx1 :=
        idx0 - q.id,
        untitled
    'search': out <~ let _qs = set(trigrams(pad(q.qtext))) in { e | _e <- set(values(shared(_qs, idx1))), !(_e.n * 10 < 3 * size(_qs)), e <- idx0[_e.k], similar(e.title, q.qtext) }".
  Proof. vm_compute. reflexivity. Qed.
End Fuzzy.

Module User.
  Import UserSearch.
  Definition ab : list abbrev :=
    (idxs "users" "idx" 3 ++ [("shared(_qs, idx1)", None, fiat2.index.TrigramIndex.counts (EVar "_qs") (idx_at "idx1") (fiat2.index.TrigramIndex.counts_ann "id" (Some row_ty)));
                              ("first_named", None, the (by_id_order_where (EBinop OEq (EAccess (EVar "u") "name") (field "token"))));
                              ("first_named", None, the (by_id_order_t named))])%list.
  Example printed_source : print_scommand ab source =
"table users : list {id: string, name: string} where unique(id) in
for q in queries:
  switch q.op:
    'add': users := q{id, name} :: users
    'remove': users := [u | u <- users, u.id != q.id]
    'find': out <~ {row: match fold([u | u <- users, u.id == q.token], none, (found, u) -> some(u)) with none -> first_named | some u -> some(u), suggested: ∅}
    'suggest': out <~ {row: none, suggested: set([u | u <- users, contains(u.name, q.token)])}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut users = {idx0 = unique_index(id), idx1 = tri_index(name, id, ''), idx2 = bag_index(name)} in
for q in queries:
  switch q.op:
    'add':
      if bag(idx0[q.id]) == {||} then
        idx0, idx1, idx2 :=
          idx0[q.id := q{id, name}],
          fold(words('', q.name), idx1, (_wacc, _w) -> fold(trigrams(pad(_w)), _wacc, (_gacc, _g) -> _gacc[_g += {q.id}])),
          idx2[q.name += {|q{id, name}|}]
    'remove':
      let _found = idx0[q.id] in
      idx0, idx1, idx2 :=
        idx0 - q.id,
        match _found with none -> idx1 | some _r -> fold(words('', _r.name), idx1, (_wacc, _w) -> fold(trigrams(pad(_w)), _wacc, (_gacc, _g) -> _gacc[_g -= {_r.id}])),
        match _found with none -> idx2 | some _tup -> idx2[_tup.name -= {|_tup|}]
    'find': out <~ {row: match idx0[q.token] with none -> first_named | some u -> some(u), suggested: ∅}
    'suggest': out <~ {row: none, suggested: if 0 < size(set(trigrams(q.token))) && words('', q.token) == [q.token] then (let _qs = set(trigrams(q.token)) in { u | _e <- set(values(shared(_qs, idx1))), !(_e.n * 1 < 1 * size(_qs)), u <- idx0[_e.k], contains(u.name, q.token) }) else set({| u | u <- values(idx0), contains(u.name, q.token) |})}".
  Proof. vm_compute. reflexivity. Qed.
End User.

Module Entity.
  Import EntityRegistry.
  Definition ab : list abbrev := (idxs "config_entries" "cf" 1 ++ idxs "devices" "dv" 2 ++ idxs "entities" "en" 5 ++
                     [("moved", Some "e", moved); ("cleared", Some "e", cleared); ("cleared", Some "e", with_area (EAtom (ANone None))); ("of_entry", None, of_entry);
                      ("in_area", None, in_area); ("devices_in_area", None, devices_in_area); ("unplugged", Some "e", unplugged);
                      ("unplugged", Some "e", with_device (EAtom (ANone None))); ("on_device", None, on_device);
                      ("of_device_entry", None, of_device_entry); ("registered", None, registered);
                      ("registered", None, registered_t); ("taken", None, taken); ("taken", None, taken_t);
                      ("entry_missing", None, entry_missing); ("entry_missing", None, entry_missing_t)])%list.
  Example printed_source : print_scommand ab source =
"table config_entries : list {domain: string, id: string} where unique(id) in
table devices : list {area_id: option string, id: string} where unique(id) in
table entities : list {area_id: option string, config_entry_id: option string, device_id: option string, domain: string, entity_id: string, platform: string, unique_id: string} where unique(entity_id), unique(domain, platform, unique_id), config_entry_id -> config_entries.id, device_id -> devices.id in
for q in queries:
  switch q.op:
    'add_config_entry': config_entries := {domain: q.entry_domain, id: q.entry_id} :: config_entries
    'remove_config_entry':
      entities := [e | e <- entities, e.config_entry_id != some(q.entry_id)];
      config_entries := [c | c <- config_entries, c.id != q.entry_id]
    'add_device': devices := {area_id: q.area_id, id: q.device} :: devices
    'move_device': devices := [if d.id == q.device then {area_id: q.area_id, id: d.id} else d | d <- devices]
    'create':
      entities := q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id} :: entities
      otherwise out <~ match registered with none -> {error: some(if taken then 'Entity with this ID is already registered' else if entry_missing then 'Can't link entity to unknown config entry ' ++ (q.config_entry_id ?? '') else 'Device ' ++ (q.device_id ?? '') ++ ' does not exist'), id: none, ids: ∅, row: none} | some _id -> {error: none, id: some(_id), ids: ∅, row: none}
    'update': entities := [if e.entity_id == q.entity_id then moved(e) else e | e <- entities]
    'remove': entities := [e | e <- entities, e.entity_id != q.entity_id]
    'area_removed':
      devices := [if d.area_id == q.area_id then {area_id: none, id: d.id} else d | d <- devices];
      entities := [if e.area_id == q.area_id then cleared(e) else e | e <- entities]
    'device_removed':
      entities := [e | e <- entities, !(e.device_id == some(q.device) && e.config_entry_id == q.config_entry_id)];
      entities := [if e.device_id == some(q.device) then unplugged(e) else e | e <- entities];
      devices := [d | d <- devices, d.id != q.device]
    'by_entity_id': out <~ {error: none, id: none, ids: ∅, row: fold([e | e <- entities, e.entity_id == q.entity_id], none, (found, e) -> some(e))}
    'by_triple': out <~ {error: none, id: fold([e | e <- entities, e.domain == q.domain && e.platform == q.platform && e.unique_id == q.unique_id], none, (found, e) -> some(e.entity_id)), ids: ∅, row: none}
    'by_config_entry': out <~ {error: none, id: none, ids: set([e.entity_id | e <- entities, e.config_entry_id == q.config_entry_id]), row: none}
    'by_device': out <~ {error: none, id: none, ids: set([e.entity_id | e <- entities, e.device_id == q.device_id]), row: none}
    'by_area': out <~ {error: none, id: none, ids: set([e.entity_id | e <- entities, e.area_id == q.area_id]), row: none}
    'target_area': out <~ {error: none, id: none, ids: set([e.entity_id | e <- entities, e.area_id == q.area_id]) ∪ set([e.entity_id | d <- devices, e <- entities, d.area_id == q.area_id, e.device_id == some(d.id), e.area_id == none]), row: none}".
  Proof. vm_compute. reflexivity. Qed.
  Example printed_target : print_command ab target =
"let mut config_entries = {idx0 = unique_index(id)} in
let mut devices = {idx0 = unique_index(id), idx1 = bag_index(area_id)} in
let mut entities = {idx0 = unique_index(entity_id), idx1 = unique_index(domain, platform, unique_id), idx2 = bag_index(config_entry_id), idx3 = bag_index(device_id), idx4 = bag_index(area_id)} in
for q in queries:
  switch q.op:
    'add_config_entry': if bag(cf0[q.entry_id]) == {||} then cf0 := cf0[q.entry_id := {domain: q.entry_domain, id: q.entry_id}]
    'remove_config_entry':
      let _found = en2[some(q.entry_id)] in
      en0, en1, en2, en3, en4 :=
        fold(list(_found ?? {||}), en0, (_acc, _tup) -> _acc - _tup.entity_id),
        fold(list(_found ?? {||}), en1, (_acc, _tup) -> _acc - _tup{domain, platform, unique_id}),
        en2 - some(q.entry_id),
        fold(list(_found ?? {||}), en3, (_acc, _tup) -> _acc[_tup.device_id -= {|_tup|}]),
        fold(list(_found ?? {||}), en4, (_acc, _tup) -> _acc[_tup.area_id -= {|_tup|}]);
      if (en2[some(q.entry_id)] ?? {||}) == {||} then cf0 := cf0 - q.entry_id
    'add_device':
      if bag(dv0[q.device]) == {||} then
        dv0, dv1 :=
          dv0[q.device := {area_id: q.area_id, id: q.device}],
          dv1[q.area_id += {|{area_id: q.area_id, id: q.device}|}]
    'move_device':
      let _found = dv0[q.device] in
      dv0, dv1 :=
        match _found with none -> dv0 | some _r -> dv0[_r.id := {area_id: q.area_id, id: _r.id}],
        match _found with none -> dv1 | some _tup -> dv1[_tup.area_id -= {|_tup|}][q.area_id += {|{area_id: q.area_id, id: _tup.id}|}]
    'create':
      if bag(en0[q.entity_id]) == {||} && bag(en1[q{domain, platform, unique_id}]) == {||} && (match q.config_entry_id with none -> true | some _k -> bag(cf0[_k]) != {||}) && (match q.device_id with none -> true | some _k -> bag(dv0[_k]) != {||}) then
        en0, en1, en2, en3, en4 :=
          en0[q.entity_id := q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id}],
          en1[q{domain, platform, unique_id} := q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id}],
          en2[q.config_entry_id += {|q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id}|}],
          en3[q.device_id += {|q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id}|}],
          en4[q.area_id += {|q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id}|}]
      else out <~ match registered with none -> {error: some(if taken then 'Entity with this ID is already registered' else if entry_missing then 'Can't link entity to unknown config entry ' ++ (q.config_entry_id ?? '') else 'Device ' ++ (q.device_id ?? '') ++ ' does not exist'), id: none, ids: ∅, row: none} | some _id -> {error: none, id: some(_id), ids: ∅, row: none}
    'update':
      let _found = en0[q.entity_id] in
      en0, en1, en2, en3, en4 :=
        match _found with none -> en0 | some _r -> en0[_r.entity_id := moved(_r)],
        match _found with none -> en1 | some _r -> en1[_r{domain, platform, unique_id} := moved(_r)],
        match _found with none -> en2 | some _tup -> en2[_tup.config_entry_id: {|_tup|} ~> {|moved(_tup)|}],
        match _found with none -> en3 | some _tup -> en3[_tup.device_id: {|_tup|} ~> {|moved(_tup)|}],
        match _found with none -> en4 | some _tup -> en4[_tup.area_id -= {|_tup|}][q.area_id += {|moved(_tup)|}]
    'remove':
      let _found = en0[q.entity_id] in
      en0, en1, en2, en3, en4 :=
        en0 - q.entity_id,
        match _found with none -> en1 | some _r -> en1 - _r{domain, platform, unique_id},
        match _found with none -> en2 | some _tup -> en2[_tup.config_entry_id -= {|_tup|}],
        match _found with none -> en3 | some _tup -> en3[_tup.device_id -= {|_tup|}],
        match _found with none -> en4 | some _tup -> en4[_tup.area_id -= {|_tup|}]
    'area_removed':
      let _found = dv1[q.area_id] in
      dv0, dv1 :=
        fold(list(_found ?? {||}), dv0, (_acc, _tup) -> let _tup = {area_id: none, id: _tup.id} in _acc[_tup.id := _tup]),
        fold(list(_found ?? {||}), dv1, (_acc, _tup) -> let _acc = _acc[_tup.area_id -= {|_tup|}] in let _tup = {area_id: none, id: _tup.id} in _acc[_tup.area_id += {|_tup|}]);
      let _found = en4[q.area_id] in
      en0, en1, en2, en3, en4 :=
        fold(list(_found ?? {||}), en0, (_acc, _tup) -> _acc[_tup.entity_id := cleared(_tup)]),
        fold(list(_found ?? {||}), en1, (_acc, _tup) -> _acc[_tup{domain, platform, unique_id} := cleared(_tup)]),
        fold(list(_found ?? {||}), en2, (_acc, _tup) -> _acc[_tup.config_entry_id: {|_tup|} ~> {|cleared(_tup)|}]),
        fold(list(_found ?? {||}), en3, (_acc, _tup) -> _acc[_tup.device_id: {|_tup|} ~> {|cleared(_tup)|}]),
        fold(list(_found ?? {||}), en4, (_acc, _tup) -> _acc[_tup.area_id -= {|_tup|}][none += {|cleared(_tup)|}])
    'device_removed':
      let _found = en3[some(q.device)] in
      en0, en1, en2, en3, en4 :=
        fold(list({| e | e <- _found ?? {||}, e.config_entry_id == q.config_entry_id |}), en0, (_acc, _tup) -> _acc - _tup.entity_id),
        fold(list({| e | e <- _found ?? {||}, e.config_entry_id == q.config_entry_id |}), en1, (_acc, _tup) -> _acc - _tup{domain, platform, unique_id}),
        fold(list({| e | e <- _found ?? {||}, e.config_entry_id == q.config_entry_id |}), en2, (_acc, _tup) -> _acc[_tup.config_entry_id -= {|_tup|}]),
        fold(list({| e | e <- _found ?? {||}, e.config_entry_id == q.config_entry_id |}), en3, (_acc, _tup) -> _acc[_tup.device_id -= {|_tup|}]),
        fold(list({| e | e <- _found ?? {||}, e.config_entry_id == q.config_entry_id |}), en4, (_acc, _tup) -> _acc[_tup.area_id -= {|_tup|}]);
      let _found = en3[some(q.device)] in
      en0, en1, en2, en3, en4 :=
        fold(list(_found ?? {||}), en0, (_acc, _tup) -> _acc[_tup.entity_id := unplugged(_tup)]),
        fold(list(_found ?? {||}), en1, (_acc, _tup) -> _acc[_tup{domain, platform, unique_id} := unplugged(_tup)]),
        fold(list(_found ?? {||}), en2, (_acc, _tup) -> _acc[_tup.config_entry_id: {|_tup|} ~> {|unplugged(_tup)|}]),
        fold(list(_found ?? {||}), en3, (_acc, _tup) -> _acc[_tup.device_id -= {|_tup|}][none += {|unplugged(_tup)|}]),
        fold(list(_found ?? {||}), en4, (_acc, _tup) -> _acc[_tup.area_id: {|_tup|} ~> {|unplugged(_tup)|}]);
      if (en3[some(q.device)] ?? {||}) == {||} then
        dv0, dv1 :=
          dv0 - q.device,
          match dv0[q.device] with none -> dv1 | some _tup -> dv1[_tup.area_id -= {|_tup|}]
    'by_entity_id': out <~ {error: none, id: none, ids: ∅, row: en0[q.entity_id]}
    'by_triple': out <~ {error: none, id: registered, ids: ∅, row: none}
    'by_config_entry': out <~ {error: none, id: none, ids: { e.entity_id | e <- set(en2[q.config_entry_id] ?? {||}) }, row: none}
    'by_device': out <~ {error: none, id: none, ids: { e.entity_id | e <- set(en3[q.device_id] ?? {||}) }, row: none}
    'by_area': out <~ {error: none, id: none, ids: { e.entity_id | e <- set(en4[q.area_id] ?? {||}) }, row: none}
    'target_area': out <~ {error: none, id: none, ids: { e.entity_id | e <- set(en4[q.area_id] ?? {||}) } ∪ { e.entity_id | d <- set(dv1[q.area_id] ?? {||}), e <- set(en3[some(d.id)] ?? {||}), e.area_id == none }, row: none}".
  Proof. vm_compute. reflexivity. Qed.
End Entity.

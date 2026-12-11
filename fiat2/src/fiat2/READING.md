# Reading guide

Paths are relative to `src/fiat2/`. Line numbers are as of commit a579477; the grid index came after.

## Order

| step | files | lines | read for |
|---|---|---|---|
| 1 | `Language.v`, `Value.v`, `Interpret.v` | 1.5k | the core: exprs, commands, `invariant`, dictionaries |
| 2 | `TypeSystem.v` (rules only), `FlatmapForms.v`, `KeyForms.v` | 2k | typing; the filter/projection notations every matcher uses; `key_at` |
| 3 | `TransfSound.v`, `Invariant.v` | 1.6k | what "sound" means for each kind of rule |
| 4 | `constraint/` | 2.2k | declared constraints, elaboration to guards, the guard rewrites |
| 5 | `index/IndexInterface.v`, `IndexTransf.v`, `CompoIndex.v`, `IndexUtils.v` | 1.7k | how an index is created and its invariant installed |
| 6 | `index/DictIndex.v`, `ListIndex.v`, `RangeIndex.v`, `UniqueIndex.v` | 3.6k | the main index kinds and their rules |
| 7 | `index/CountIndex.v`, `MinIndex.v`, `TrigramIndex.v`, `Cleanup.v`, `ShareLookup.v` | 3.8k | the remaining kinds; cleanups |
| 8 | `rules/CollectionTransf.v`, `FlatmapTransf.v`, `KeyRecord.v`, `OrientEq.v`, `SplitAnd.v`, `BoolTransf.v`, `EraseField.v` | 2k | the rules that are not about one index kind |
| 9 | `pipeline/Pipeline.v` | 0.3k | how the pieces compose, and the top theorem |
| 10 | `eval/` | 2k | the examples |

You can skim `Utils.v`, `TypeSound.v`, `StringFacts.v` and `Substitute.v`. They are mechanical support, and only their statements are cited elsewhere.

## Soundness framework (`Invariant.v`, `TransfSound.v`)

- **`invariant`** (`Language.v:361`) has two forms:
  - `ConstraintInv tbl path row cond`: every row at `path` of `tbl` satisfies `cond`.
  - `IndexInv tbl id_path aux_path hole to_idx`: the value at `aux_path` equals `to_idx` applied to the value at `id_path`.
  - Their meaning is `inv_holds` (`Invariant.v:128`).
- **Where invariants live:** each `CLetMut` carries its own. `maintains_invs` (`:153`) says that a command keeps the invariants in scope.
  - `fold_command_with_ictx` (`:797`) walks a command, handing each rule the invariant context (ictx) in scope.
- **Six soundness notions.** A notion is named `<object>_sound` when context-free and `<object>_ictx_sound`
  when it may assume the invariant context holds:

  | object | context-free | context-aware |
  |---|---|---|
  | expression rewrite at a node | `expr_rule_sound` (`TransfSound.v:42`) | `expr_rule_ictx_sound` (`Invariant.v:819`) |
  | written expression of an assignment | — | `assign_rule_ictx_sound` (`:907`) |
  | command rewrite at a node | — | `cmd_rule_ictx_sound` (`:885`) |
  | whole-program pass | `pass_sound` (`TransfSound.v:23`) | `pass_ictx_sound` (`:416`) |

  - `pass_ictx_sound`: a pass keeps the context maintained and computes the same stores wherever it holds.
    `pass_sound` only keeps well-typedness, for the erasure passes, which remove what the invariants refer to.
  - `expr_rule_ictx_sound`: a rewrite may assume the context it is handed.
  - `cmd_rule_ictx_sound`: a command rule is handed the context collected so far and must be sound in every
    larger one, as a command can write and must not break invariants it was not told about.
  - `assign_rule_ictx_sound`: a rewrite of `e` in `x := e` may also assume the context holds after the write,
    which the original write guarantees; it must compute the same value, so the new write keeps the context too.
    UniqUpdate and UniqUpdateWhere need this.
- **Lemmas about the notions:**
  - composition: `pass_sound_compose`, `pass_ictx_sound_compose`, `expr_rule_sound_compose`;
  - embeddings, named `<from>__<to>`: `expr_rule_sound__expr_rule_ictx_sound`,
    `assign_rule_ictx_sound__cmd_rule_ictx_sound`, `pass_ictx_sound__cmd_rule_ictx_sound`;
  - constructors of `expr_rule_ictx_sound` from a rule's shape, named `<shape>_expr_rule_ictx_sound`:
    `gated_dep` (`:825`: a gate on the context, and a rewrite that reads it and is sound where it holds),
    `gated_ictx` (the rewrite does not read it), `gated` (the rewrite is context-free) and `dep` (no gate, and a
    rewrite that reads the context but is context-free for each one);
  - identities: `id_expr_rule_ictx_sound`, `id_cmd_rule_ictx_sound`;
  - lifting, named after the function: `fold_command_with_ictx_sound` (`:1199`) turns an `expr_rule_ictx_sound`
    and a `cmd_rule_ictx_sound` rule into a `pass_ictx_sound` pass; `at_letmut_sound` (`:1317`) restricts a
    `pass_sound` pass to one table's binder.
- **Top level** (`pipeline/Pipeline.v`). `compile` (`:95`) typechecks the elaborated source program, then runs
  the invariant passes and then the erasure passes. `compile_sound` (`:140`) is compiler correctness: the target
  is well-typed and means the same as `elab nil sc` in every well-formed store and environment, with no
  invariants in the statement. It is not `pass_sound` of the passes, which would be false, as they trust the
  invariants on each `CLetMut`. It chains:
  1. `elab_prog_maintains_invs` (`constraint/Surface.v:215`): the elaborated source maintains its invariants in the
     empty context, as writes are guarded and tables start empty;
  2. `run_inv_passes` (`:106`): the `pass_ictx_sound` passes at the empty context, which always holds;
  3. `run_wt_passes` (`:123`): the `pass_sound` erasure passes;
  4. `command_typechecker_preserve_sem` (`TypeSound.v:2098`): the typechecked program means the same as the
     elaborated one.

  An annotated program (`anno_program`, `:65`) is a program and the indexes chosen for each table.
  `compile_anno` (`:305`) is `compile` with Guard, KeyRecord and OrientEq, each table's CreateIdxs, the rules in
  `rule_order` (`:55`) and the cleanups (`pass_of_sound`, `guard_pass_sound`, `cleanup_pass_sound`), then an
  erasure of each indexed table's list, which leaves a list some read still needs (`erase_dead_field_at_sound`).
  `compile_anno_sound` (`:382`) is what each example's `target_sound` applies.

- **Selector** (`pipeline/Selector.v`). `select` (`:167`) chooses the indexes of an annotated program.
  - `normalize` (`:154`) runs the rules that bring reads into the shapes the index rules match, with no index.
  - `node_demand` (`:46`) classifies each read of a table with the index rules' own matchers: a key equality,
    a range, a minimum, a count, a nearness, a similarity or a containment.
  - `choices_of` (`:124`) maps the demands to indexes: a unique index on each declared key, a list index on an
    attribute some read needs in order, a bag index on another single-attribute equality, and the index each
    other demand names. A trigram index is keyed by the first single-attribute key; a grid's cells are twice
    the largest radius.
  - No proof is needed: `compile_anno_sound` holds for any annotation.

## Constraints (`constraint/`)

- **`Surface.v`:** `SLetConstrained` declares a table with row conditions.
  - `elab` (`:46`) turns the conditions into `ConstraintInv`s.
  - It also guards every assignment that could break them with the general check, which re-tests every row.
- **`KeyCheck.v`:** the two constraint forms.
  - `unique_cond` is a key on a list of attributes.
  - `foreign_key_cond` / `fk_cond_at` is a foreign key: an optional attribute that, when set, is the referenced attribute of some row of another table.
- **`GuardRules.v`:** `guard_rule` (`:487`, sound by `guard_rule_sound` at `:1302`) replaces a general check with a cheap one. The header comment lists every case. Each case is decided by `classify_write` on the written expression (cons, snoc, filter, update by key, upsert) and the constraint kind.
  - **Written table:**
    - a key is checked by a lookup of the new key;
    - deletes need no check;
    - an update that keeps the key needs no check;
    - an update by another key is checked by a lookup of the new key;
    - an upsert on a key attribute needs no check;
    - a condition that reads no table is tested on the new row only;
    - a foreign key needs no check at an update that keeps or clears its attribute.
  - **Referenced table:**
    - inserts, and updates that keep the referenced attribute, need no check;
    - a delete by the referenced attribute is checked by a lookup among the referencing rows.

## Indexes

**Creation.**
- `IndexInterface.index` (`index/IndexInterface.v`) is a fold `to_idx` over the table, plus its type.
- `create_idx` (`IndexTransf.v:963`) turns `let mut tbl := e` into `let mut tbl := {tbl: e; idx: to_idx e}`. It rewrites every assignment to keep `idx` in step, and adds an `IndexInv`.
- `create_idxs` (`CompoIndex.v:135`) does this for several indexes at once: it creates them as one record `idx0, idx1, …`, then gives each member its own invariant.
  - "Compo" means a composite *of indexes*. It is not a composite key; composite keys are the key lists of the unique index.
- After creation, every write is `tbl := {tbl: e'; idx: to_idx e'}`: the index is recomputed from scratch.

**The two-stage pattern every index kind follows.**
1. *Semantic rewrites* turn `to_idx e'` into an incremental form over `to_idx` of the *old* table. For example, a fold over a cons becomes one insert into the old index, and a filter becomes a delete. Reads of `tbl` become reads of `to_idx tbl` (lookup rules). None of these mention the stored index.
2. A *Read rule* replaces each `to_idx tbl` with the stored `tbl.idx_i`, justified by the `IndexInv` in the context.
   - Then `EraseField` drops `tbl.tbl` if nothing reads it.

**Representations.** All index kinds but min are dictionaries; they differ in key and bucket.

| kind | `index_choice` | key | bucket | fold | file |
|---|---|---|---|---|---|
| dictionary | `DictIdx a` | `x.a` | bag of rows | `dict_fold Unranged a` | `DictIndex.v:21` |
| list | `ListIdx a` | `x.a` | list of rows, in the table's order | `list_fold a` | `ListIndex.v:18` |
| ranged | `RangeIdx a` | `x.a` (int) | bag of rows | `dict_fold Ranged a` | same, rules in `RangeIndex.v` |
| unique | `UniqIdx ks` | `key_at ks x` (attribute, or record of attributes) | one row | `uniq_fold ks` | `UniqueIndex.v` |
| trigram | `TriIdx a pk seps` | each trigram of each word of `x.a` | set of primary keys | `tri_fold` | `TrigramIndex.v:29` |
| count | `CountIdx ks` | `key_at ks x`; `nil` gives the total | number of rows | `count_fold ks` | `CountIndex.v:20` |
| min | `MinIdx a` | not a dictionary | the least `x.a` (int), or none | `least a` | `MinIndex.v:13` |
| grid | `GridIdx ax ay cs` | the cell `{cx: x.ax / cs, cy: x.ay / cs}` | bag of rows | `grid_fold` | `GridIndex.v` |

The dictionary and grid indexes share their insert, remove and update steps (`key_body`, `key_remove_body`, `key_update_body` in `DictIndex.v`), which are parametrized by the key expression; the value-level lemmas take the key as a function `kf`.

## Rule catalogue

`rule` and the mapping from each rule to its function are in `pipeline/Pipeline.v` (`expr_rule_of`, `cmd_rule_of`). "Gate" is what a rule checks in the context before it fires; "—" means it fires on syntax alone. Each soundness theorem is named after the function, with `_sound` appended.

**Shared and normalizing**

Guard (`guard_rule`, above) is not chosen: `guard_pass` (`pipeline/Pipeline.v:275`) runs it first on every program, and it is the identity on a table without constraints.

| rule | function | rewrites | gate |
|---|---|---|---|
| KeyRecord | `key_record_head` (`rules/KeyRecord.v:38`) | `x.a1 = k1 && … ` → `{a1: x.a1, …} = {a1: k1, …}` | — |
| OrientEq | `orient_eq_head` (`rules/OrientEq.v:22`) | `k = x.a` → `x.a = k` in a flatmap condition | — |
| SwapFlatmapIf | `swap_flatmap_if_head` (`rules/FlatmapTransf.v:7`) | `flatmap(e1, x, if p then e2 else [])`, `x` not free in `p` → `if p then flatmap(e1, x, e2) else []` | — |
| IfIntoFlatmap | `if_nil_into_flatmap_head` (`:84`) | `flatmap(e1, x, if p then e2 else [])`, `e2` not `[x]` → `flatmap([x \| x <- e1, p], x, e2)` | — |
| SplitAnd | `split_and_head` (`rules/SplitAnd.v:29`) | bag filter on `p && q` → filter on `q` of the filter on `p` | `split_served`: an index serves `p` but not `p && q` |
| AnnotateCollection | `annotate_collection` (`rules/CollectionTransf.v:6`) | order-insensitive list reads (sort, sum, length, min, `= []`) → bag or set form | — |
| PushDownCollection | `push_down_collection` (`:51`) | pushes `OBagOfList`/`OSetOfList` into flatmaps, cons and `if` | — |
| SetFilterBag | `set_filter_bag_head` (`:65`) | set filter of `OSetOfList l` → `OSetOfBag` of the bag filter | — |

**Writes** (the semantic stage)

| rule | function | rewrites | gate |
|---|---|---|---|
| FoldCons | `fold_cons_head` (`DictIndex.v:59`) | fold over `r :: l` → step on fold over `l` (every kind's insert) | — |
| DictSnoc | `dict_snoc_head` (`:79`) | fold over `l ++ [r]` → fold over `r :: l` | — |
| DictDelete | `dict_delete_head` (`:96`) | dict index of a delete by its own attribute → `ODelete` of the bucket | — |
| DictRemove | `dict_remove_head` (`:118`) | dict index of any delete → remove each dropped row from its bucket | `rows_served` picks bag or list rows |
| DictUpdate | `dict_update_head` (`:139`) | dict index of an update → move each changed row | `rows_served` |
| ListDelete | `list_delete_head` (`ListIndex.v:65`) | list index of a delete by its own attribute → `ODelete` of the bucket | — |
| ListRemove | `list_remove_head` (`:78`) | list index of any delete → drop each dropped row from its bucket, keeping the order | `rows_served` picks bag or list rows |
| RangeWrite | `range_write_head` (`RangeIndex.v:74`) | ranged index of a range filter → `ODictRange` / `ODictRangeDelete` | — |
| UniqUpdate | `uniq_update_rule` (`UniqueIndex.v:1134`, assign) | unique index of an update by key → delete the old row, insert the new | key on `ka`; post-update key |
| UniqUpdateWhere | `uniq_update_where_rule` (assign) | unique index of an update on any condition → remove the changed rows, insert their new versions | key before and after; `rows_served` |
| UniqDelete | `uniq_delete_head` (`:125`) | unique index of a delete by its own key → `ODelete` | — |
| UniqCrossDelete | `uniq_cross_delete_head` (`:132`) | unique index on `ks` of a delete by key `ks'` → find the row through the index on `ks'`, then delete its key on `ks` | both keys declared |
| UniqDeleteWhere | `uniq_delete_where_head` (`:286`) | unique index of a delete on any condition → remove each dropped row by key | key declared; `rows_served` |
| TriDelete | `tri_delete_rule` (`TrigramIndex.v:1709`) | trigram index of a delete by key → remove that row's key from its trigrams' buckets | key on `pk` |
| CountDelete | `count_delete_head` (`CountIndex.v:112`) | count index of a delete by its own key → `ODelete` | — |
| CountKeyDelete | `count_key_delete_head` (`:137`) | count index of a delete by a unique key → decrement the row's key, found through the unique index | key declared |
| CountSub | `count_sub_head` (`:163`) | total count of any delete → total minus the count of the removed rows | — |
| MinCons | `min_cons_head` (`MinIndex.v:48`) | min index of `r :: l` → `r.a` compared with the min index of `l` | — |
| MinWrite | `min_write_rule` (`:166`) | min index after any other write → `ODictMinKey` of the ranged index after that write, as MinKey | stored ranged index on `a` |
| MinSkipDelete | `min_skip_delete` (`:89`, command) | delete of the rows with `x.a < hi` → the same, if the least `x.a` is below `hi`; before CreateIdxs | — |
| GridRemove, GridUpdate | `grid_remove_head`, `grid_update_head` (`GridIndex.v`) | grid index of a delete or update → move each touched row out of, or between, cells | `rows_served` |

**Reads**

| rule | function | rewrites | gate |
|---|---|---|---|
| DictLookup | `dict_lookup_rule` (`DictIndex.v:935`) | bag filter `x.a = k` → bucket lookup | stored dict index on `a` |
| ListLookup | `list_lookup_rule` (`ListIndex.v:670`, head at `:117`) | list filter `x.a = k`, or its bag → bucket lookup, in order | stored list index on `a` |
| RangeLookup | `range_lookup_rule` (`RangeIndex.v:538`) | bag filter on a range of `x.a` → values of `ODictRange` | stored ranged index |
| MinKey | `min_key_rule` (`:524`) | `min {x.a}` → `ODictMinKey` | stored ranged index |
| MinSkip | `min_skip_rule` (`MinIndex.v:173`) | bag filter `x.a < hi` → the same if the least `x.a` is below `hi`, else empty | stored min index |
| UniqLookup | `uniq_lookup_rule` (`UniqueIndex.v:964`) | key filter → probe | key declared and stored |
| UniqScan | `uniq_scan_rule` (`:634` head) | `OBagOfList l` → `ODictValues` of a stored unique index | key declared and stored |
| TriLookup | `tri_lookup_rule` (`TrigramIndex.v:950`) | word-similarity filter → count prefilter over buckets, recheck | stored trigram index + key |
| TriContains | `tri_contains_rule` (`:1270`) | substring filter → guarded probe of all the pattern's trigrams, recheck; scan otherwise | same |
| CountLookup | `count_lookup_rule` (`CountIndex.v:606`) | count of a key filter, or of all rows → lookup | stored count index |
| GridNear | `grid_near_rule` (`GridIndex.v`) | rows within distance r of a point → the 2x2 cells from the cell of the point less r, rechecked | stored grid index with cells at least 2r wide |

**Index reads** (the second stage): DictRead, ListRead, UniqRead, TriRead, CountRead, GridRead and MinRead replace each fold with the stored aux; MinRead runs with the lookups, before MinKey.

**Cleanups** (`index/Cleanup.v`, `BoolTransf.v`). These run after the chosen rules, always, in a fixed order. Each saves a constant amount of work:
- **ReuseLookup** (`:213`): reuses a repeated lookup.
- **KeepProbedKey** (`:794`): a probed row put back under its own key needs no delete.
- **KeepKey** (`:151`) and **KeepKeyRows** (`:81`): the same for one row, and for a fold of rows.
- **SameBucket** (`:105`): a row updated within its bucket is replaced in place.
- **SingleRow** (`:35`) and **SingleListRow** (`:44`): a fold over a probe, as a bag or a list, becomes a match.
- **UnusedLet** (`:52`) drops a let whose variable is unused, and **SomeId** (`:59`) a match that rebuilds its option.
- **AndTrue** and **IfConst**.
- **ShareUpdates** and **ShareLookups** (`ShareLookup.v:123` and `:121`): an update of a stored dictionary, then a lookup in one, made twice or more in an expression, once where it is always made, is made once first, bound by a let. An unverified search picks what to share, and `share` (`:16`), the replacement, is proved sound in general (`share_sem`, `share_ty`).

**Pipeline** (`pipeline/Pipeline.v`). `compile_anno` runs:
1. Guard;
2. KeyRecord, OrientEq, MinSkipDelete for each min index, each table's CreateIdxs, then `rule_order`, each as a pass over the whole program;
3. the cleanups;
4. the erasures.

`compile_anno_sound` (`:382`) is the top theorem. `rows_served` and `split_served` are the places that combine index kinds: the first lets the write rules use the bag form of rows only when a stored index serves them, or serves the first conjunct of a `p && q` that SplitAnd then splits; the second lets SplitAnd split only there.

## Examples × rules

Every example runs every rule, in `rule_order`. FoldCons and PushDownCollection fire in all ten; the table lists the
other rules that fire, those whose removal changes the compiled program.

| example | indexes | rules that fire |
|---|---|---|
| ProviderRegistry | Uniq id, Uniq alias | UniqUpdate, UniqDelete, UniqCrossDelete, AnnotateCollection, UniqLookup, UniqRead |
| AreaRegistry | Uniq id, Uniq name, Dict floor | UniqUpdate, UniqUpdateWhere, UniqDelete, UniqCrossDelete, DictRemove, DictUpdate, IfIntoFlatmap, AnnotateCollection, SetFilterBag, UniqLookup, DictLookup, UniqRead, DictRead |
| InformerCache | Uniq key, Dict namespace, Count namespace | UniqDelete, DictRemove, CountKeyDelete, AnnotateCollection, CountLookup, UniqLookup, DictLookup, UniqRead, DictRead, CountRead |
| EntityRegistry | 1 + 2 + 5 indexes, two foreign keys | KeyRecord, UniqUpdate, UniqUpdateWhere, UniqDelete, UniqCrossDelete, UniqDeleteWhere, DictDelete, DictRemove, DictUpdate, SwapFlatmapIf, IfIntoFlatmap, SetFilterBag, SplitAnd, UniqLookup, DictLookup, UniqRead, DictRead |
| WindowStore | Range start | RangeWrite, IfIntoFlatmap, AnnotateCollection, SplitAnd, RangeLookup, DictRead |
| FuzzySearch | Uniq id, Tri title | UniqDelete, TriDelete, TriLookup, UniqRead, TriRead |
| UserSearch | Uniq id, Tri name, Dict name | UniqDelete, DictRemove, TriDelete, IfIntoFlatmap, AnnotateCollection, TriContains, SetFilterBag, UniqLookup, DictLookup, UniqScan, UniqRead, DictRead, TriRead |
| DelayingQueue | Uniq data, Range ready_at, Min ready_at | MinSkipDelete, UniqUpdate, MinCons, MinWrite, RangeWrite, UniqDeleteWhere, DictUpdate, IfIntoFlatmap, AnnotateCollection, MinSkip, MinRead, UniqLookup, RangeLookup, UniqRead, DictRead |
| InFlightRequests | Uniq id, List node, Count node, Count total, Range deadline | UniqDelete, UniqDeleteWhere, DictRemove, ListDelete, ListRemove, CountDelete, CountKeyDelete, CountSub, IfIntoFlatmap, AnnotateCollection, SetFilterBag, CountLookup, UniqLookup, ListLookup, RangeLookup, UniqRead, DictRead, ListRead, CountRead |
| MarkerGrid | Uniq id, Grid (x, y) with cells 160 wide | UniqUpdate, UniqDelete, GridRemove, GridUpdate, UniqLookup, GridNear, UniqRead, GridRead |

`rule_order` puts each rule after the rules that produce its input, and before the more general rules matching
the same term, in five groups:
1. updates and inserts (UniqUpdate, UniqUpdateWhere, MinCons, MinWrite, DictSnoc, FoldCons), the min index's
   before the rules that rewrite the ranged index it reads;
2. deletes, the specific before the general (RangeWrite before DictRemove, UniqDelete before UniqCrossDelete before
   UniqDeleteWhere, DictDelete before DictRemove, ListDelete before ListRemove);
3. normalizing reads (SwapFlatmapIf, IfIntoFlatmap, AnnotateCollection, PushDownCollection, then TriLookup and
   TriContains, which match the set form SetFilterBag replaces, then SetFilterBag and SplitAnd);
4. lookups, CountLookup before ListLookup and UniqScan last;
5. reads.

## Open questions to settle while reading

These bear on the selector and the OCaml backend.

- **Rules no example uses:** DictSnoc and OrientEq, which appear only in tests, and MinKey, whose head MinWrite applies.
- **Rule order:** fixed by `rule_order`; each constraint in it is one rule producing another's input, or a specific rule
  preceding a more general one matching the same term.
- **Silent rules:** a rule that does not match leaves the program unchanged. A selector can measure whether a rule fired only by comparing outputs.
- **Selector:** it chooses each table's indexes, not the rules or the erasures. On all ten examples it chooses the hand-written indexes; it was developed on four that cover every index kind (EntityRegistry, InFlightRequests, UserSearch, MarkerGrid), and the order of kinds in its output was set to keep the hand-written index names.
- **Backend:** the target language is `command` with dictionaries of two kinds (`Unranged`, `Ranged`: hash map and ordered map) plus bags and sets. `ODictRange`, `ODictRangeDelete` and `ODictMinKey` need an ordered map.

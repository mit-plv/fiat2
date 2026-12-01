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
| 7 | `index/CountIndex.v`, `TrigramIndex.v`, `Cleanup.v` | 3.4k | the remaining kinds; cleanups |
| 8 | `rules/CollectionTransf.v`, `KeyRecord.v`, `OrientEq.v`, `SplitAnd.v`, `BoolTransf.v`, `EraseField.v` | 2k | the rules that are not about one index kind |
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
- **Top level** (`pipeline/Pipeline.v`). `compile` (`:81`) typechecks the elaborated source program, then runs
  the invariant passes and then the erasure passes. `compile_sound` (`:126`) is compiler correctness: the target
  is well-typed and means the same as `elab nil sc` in every well-formed store and environment, with no
  invariants in the statement. It is not `pass_sound` of the passes, which would be false, as they trust the
  invariants on each `CLetMut`. It chains:
  1. `elab_prog_maintains_invs` (`constraint/Surface.v:215`): the elaborated source maintains its invariants in the
     empty context, as writes are guarded and tables start empty;
  2. `run_inv_passes` (`:92`): the `pass_ictx_sound` passes at the empty context, which always holds;
  3. `run_wt_passes` (`:109`): the `pass_sound` erasure passes;
  4. `command_typechecker_preserve_sem` (`TypeSound.v:2098`): the typechecked program means the same as the
     elaborated one.

  `compile_anno` (`:273`) is `compile` with the passes of an annotated program: Guard, the chosen rules, the
  cleanups (`pass_of_sound`, `guard_pass_sound`, `cleanup_pass_sound`) and the erasures
  (`erase_dead_field_at_sound`). `compile_anno_sound` (`:349`) is what each example's `target_sound` applies.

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

**Representations.** All index kinds are dictionaries; they differ in key and bucket.

| kind | `index_choice` | key | bucket | fold | file |
|---|---|---|---|---|---|
| dictionary | `DictIdx a` | `x.a` | bag of rows | `dict_fold Unranged a` | `DictIndex.v:21` |
| list | `ListIdx a` | `x.a` | list of rows, in the table's order | `list_fold a` | `ListIndex.v:18` |
| ranged | `RangeIdx a` | `x.a` (int) | bag of rows | `dict_fold Ranged a` | same, rules in `RangeIndex.v` |
| unique | `UniqIdx ks` | `key_at ks x` (attribute, or record of attributes) | one row | `uniq_fold ks` | `UniqueIndex.v` |
| trigram | `TriIdx a pk seps` | each trigram of each word of `x.a` | set of primary keys | `tri_fold` | `TrigramIndex.v:29` |
| count | `CountIdx ks` | `key_at ks x`; `nil` gives the total | number of rows | `count_fold ks` | `CountIndex.v:20` |
| grid | `GridIdx ax ay cs` | the cell `{cx: x.ax / cs, cy: x.ay / cs}` | bag of rows | `grid_fold` | `GridIndex.v` |

The dictionary and grid indexes share their insert, remove and update steps (`key_body`, `key_remove_body`, `key_update_body` in `DictIndex.v`), which are parametrized by the key expression; the value-level lemmas take the key as a function `kf`.

## Rule catalogue

`rule` and the mapping from each rule to its function are in `pipeline/Pipeline.v` (`expr_rule_of`, `cmd_rule_of`). "Gate" is what a rule checks in the context before it fires; "—" means it fires on syntax alone. Each soundness theorem is named after the function, with `_sound` appended.

**Shared and normalizing**

Guard (`guard_rule`, above) is not chosen: `guard_pass` (`pipeline/Pipeline.v:243`) runs it first on every program, and it is the identity on a table without constraints.

| rule | function | rewrites | gate |
|---|---|---|---|
| KeyRecord | `key_record_head` (`rules/KeyRecord.v:38`) | `x.a1 = k1 && … ` → `{a1: x.a1, …} = {a1: k1, …}` | — |
| OrientEq | `orient_eq_head` (`rules/OrientEq.v:22`) | `k = x.a` → `x.a = k` in a flatmap condition | — |
| SplitAnd | `split_and_head` (`rules/SplitAnd.v:30`) | bag filter on `x.a = k && q` → filter on `q` of the filter on `x.a = k` | — |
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
| GridRemove, GridUpdate | `grid_remove_head`, `grid_update_head` (`GridIndex.v`) | grid index of a delete or update → move each touched row out of, or between, cells | `rows_served` |

**Reads**

| rule | function | rewrites | gate |
|---|---|---|---|
| DictLookup | `dict_lookup_rule` (`DictIndex.v:935`) | bag filter `x.a = k` → bucket lookup | stored dict index on `a` |
| ListLookup | `list_lookup_rule` (`ListIndex.v:670`, head at `:117`) | list filter `x.a = k`, or its bag → bucket lookup, in order | stored list index on `a` |
| RangeLookup | `range_lookup_rule` (`RangeIndex.v:538`) | bag filter on a range of `x.a` → values of `ODictRange` | stored ranged index |
| MinKey | `min_key_rule` (`:524`) | `min {x.a}` → `ODictMinKey` | stored ranged index |
| UniqLookup | `uniq_lookup_rule` (`UniqueIndex.v:964`) | key filter → probe | key declared and stored |
| UniqScan | `uniq_scan_rule` (`:634` head) | `OBagOfList l` → `ODictValues` of a stored unique index | key declared and stored |
| TriLookup | `tri_lookup_rule` (`TrigramIndex.v:950`) | word-similarity filter → count prefilter over buckets, recheck | stored trigram index + key |
| TriContains | `tri_contains_rule` (`:1270`) | substring filter → guarded probe of all the pattern's trigrams, recheck; scan otherwise | same |
| CountLookup | `count_lookup_rule` (`CountIndex.v:606`) | count of a key filter, or of all rows → lookup | stored count index |
| GridNear | `grid_near_rule` (`GridIndex.v`) | rows within distance r of a point → the 2x2 cells from the cell of the point less r, rechecked | stored grid index with cells at least 2r wide |

**Index reads** (the second stage): DictRead, ListRead, UniqRead, TriRead, CountRead and GridRead replace each fold with the stored aux.

**Cleanups** (`index/Cleanup.v`, `BoolTransf.v`). These run after the chosen rules, always, in a fixed order. Each saves a constant amount of work:
- **ReuseLookup** (`:213`): reuses a repeated lookup.
- **KeepProbedKey** (`:794`): a probed row put back under its own key needs no delete.
- **KeepKey** (`:151`) and **KeepKeyRows** (`:81`): the same for one row, and for a fold of rows.
- **SameBucket** (`:105`): a row updated within its bucket is replaced in place.
- **SingleRow** (`:35`) and **SingleListRow** (`:44`): a fold over a probe, as a bag or a list, becomes a match.
- **UnusedLet** (`:52`) drops a let whose variable is unused, and **SomeId** (`:59`) a match that rebuilds its option.
- **AndTrue** and **IfConst**.

**Pipeline** (`pipeline/Pipeline.v`). `compile_anno` runs:
1. Guard;
2. the chosen rules, each as a pass over the whole program;
3. the cleanups;
4. the erasures.

`compile_anno_sound` (`:349`) is the top theorem. `rows_served` is the one place that combines index kinds: it lets the write rules use the bag form of rows only when a stored index serves them, or serves the equality of an `x.a = k && q` that SplitAnd then splits.

## Examples × rules

All examples use CreateIdxs, FoldCons, AnnotateCollection and PushDownCollection; the table lists the rest.

| example | indexes | rules beyond the common ones |
|---|---|---|
| ProviderRegistry | Uniq id, Uniq alias | UniqUpdate, UniqDelete, UniqCrossDelete, UniqLookup, UniqRead |
| AreaRegistry | Uniq id, Uniq name, Dict floor | + UniqUpdateWhere, DictDelete, DictRemove, DictUpdate, SetFilterBag, DictLookup, DictRead |
| InformerCache | Uniq key, Dict namespace, Count namespace | UniqDelete, UniqCrossDelete, DictDelete, DictRemove, CountKeyDelete, lookups, reads |
| EntityRegistry | 1 + 5 indexes, a foreign key | KeyRecord, UniqUpdate(Where), UniqDelete(Where), UniqCrossDelete, Dict*, SetFilterBag, SplitAnd, lookups, reads |
| WindowStore | Range start | RangeWrite, RangeLookup, DictRead |
| FuzzySearch | Uniq id, Tri title | UniqDelete, TriDelete, TriLookup, UniqLookup, UniqRead, TriRead |
| TargetResolution | 2 + 3 indexes, a foreign key | UniqUpdate, UniqDelete, DictRemove, DictUpdate, SetFilterBag, lookups, reads |
| UserSearch | Uniq id, Tri name | UniqDelete, TriDelete, TriContains, SetFilterBag, UniqLookup, UniqScan, reads |
| DelayingQueue | Uniq data, Range ready_at | UniqUpdate, UniqCrossDelete, DictUpdate, RangeWrite, UniqDeleteWhere, MinKey, RangeLookup, UniqLookup, reads |
| InFlightRequests | Uniq id, List node, Count node, Count total | UniqDelete, UniqDeleteWhere, ListDelete, ListRemove, CountDelete, CountKeyDelete, CountSub, CountLookup, UniqLookup, ListLookup, reads |
| MarkerGrid | Uniq id, Grid (x, y) with cells 160 wide | UniqUpdate, UniqDelete, GridRemove, GridUpdate, GridNear, UniqLookup, reads |

Every example lists its rules in the same shape:
1. KeyRecord, then CreateIdxs;
2. write rules;
3. AnnotateCollection and PushDownCollection;
4. read rewrites (SetFilterBag, SplitAnd, TriContains, MinKey);
5. lookups;
6. reads.

**Simplifications the headers admit to**

| example | simplification |
|---|---|
| AreaRegistry | the name stands for HA's normalized name |
| EntityRegistry | labels and config subentries left out |
| TargetResolution | child devices, floors, labels, hidden entities and categories left out |
| FuzzySearch | whole-word similarity only, blanks as the only separator, exact threshold 3/10, no ranking |
| UserSearch | no case folding, no id order |
| WindowStore | exclusive upper bound; records with the same start and key in order of value, not of put |
| DelayingQueue | an already-due item waits for the next tick; ties in ready time in order of item; no heartbeat or shutdown |
| InFlightRequests | a completion at a node with no request does nothing instead of throwing; completeLastSent and canSendMore's last-send check left out |
| MarkerGrid | integer coordinates at one zoom level; all markers at the least distance are emitted, not the first scanned; clustering itself left out |

## Open questions to settle while reading

These bear on the selector and the OCaml backend.

- **Rules no example uses:** DictSnoc and OrientEq, which appear only in tests.
- **Rule order:** the order above is followed by every example but is not enforced. A selector either fixes it as phases and searches only within them, or searches over orders.
- **Silent rules:** a rule that does not match leaves the program unchanged. A selector can measure whether a rule fired only by comparing outputs.
- **Selector search space:** the index choices for each table (`index_choice` lists in `CreateIdxs`), the rule set, and possibly erasures.
- **Backend:** the target language is `command` with dictionaries of two kinds (`Unranged`, `Ranged`: hash map and ordered map) plus bags and sets. `ODictRange`, `ODictRangeDelete` and `ODictMinKey` need an ordered map.

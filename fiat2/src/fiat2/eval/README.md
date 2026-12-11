# Evaluation examples

Programs inspired by real code, each containing standard patterns of data-intensive programming.
They are not transcriptions: each file points to the code that inspired it and says what that code is
for, but the program is ours.

The `*Test.v` files in `constraint/`, `index/` and `pipeline/` are the rules' regression tests and are
not evaluation evidence, since they were written to make the rules fire.

Tables are always lists. A read that does not need order or multiplicity says so with `OBagOfList` or
`OSetOfList`, since order is a demand of a read, not of a table; when no read needs the list, only its
indexes are stored. A read that needs the order of the rows with a given key reads it from a list index,
which keeps those rows in the table's order (`InFlightRequests.v`).

## File convention

Each file starts with a header:

```
Inspired by: <repo> <path>:<line> @ <commit>
Motivation:  what the original code is for, in a few lines, and whether it enforces the constraints the example declares
Patterns:    names from the catalogue below
Expected:    what the compiler should do, in words
```

followed by the source program, its annotated program, an `Example` pinning the selector's choice of it,
an `Example` pinning the compiler's output, and a run: a few queries exercising every operation and its edge
cases, with the outputs written by hand and checked for both the source and the compiled program (`Run.v`).

Each program is a loop over an input list `queries`, each query a record with an `op` tag and its
parameters, dispatching to one read or write; tables start empty, and reads emit their results into one
output list `out`, which the program never reads. A result has the type the original's read returns or its
callers use; an example with several kinds of result emits records with a field for each kind, the fields
that don't apply empty, as a query is a record with fields for every operation. The answers are then in
query order, so the compiler's theorem says the source and the compiled program give the same answers in
the same order, on every prefix of the queries: `out` can be read as an output stream.
Experiments scale by the generated queries: the initial adds set the table size.

## Concrete syntax

Above its source and its target, each file shows the program in a concrete syntax for presentation.
`Print.v` prints programs in it, and `Printed.v` pins what it prints for each example, with the abbreviations
of the renderings. A rendering is exact up to inlining, hoisting or sharing lets of pure expressions, reducing field accesses of
record literals, and renaming the compiler's fresh variables; `where` introduces abbreviations.

Programs:

- `table T : list row where C, ... in c`: a table, starting empty, under constraints; `unique(a, ...)` says
  no two rows agree on the attributes; `a -> U.b` says a row's attribute `a`, if `some k`, is `b` of a row of `U`
- `let mut T = {idx0 = I0, ...} in c`: a table replaced by its indexes, `T.idxi` written `idxi` when there
  is one table; `idx0, idx1 := e0, e1` sets them at once, each `ei` reading the old values, and
  `let found = e in idx0, idx1 := ...` makes a lookup or update `e` they share once
- `for q in queries: c`, `c1; c2`, `if e then c1 else c2`, `let x = e in c`, `x := e`, `x := e otherwise c`
  for a write to a table that runs `c` instead when the write would break a constraint, and `out <~ e` for
  `out := e :: out`; in the comments of an example with several kinds of result, `out <~ {f: e}` emits the
  record whose field `f` is `e` and whose other fields are empty (`none`, an empty collection, `0` or `false`)
- `switch q.op: 'a': c ...` for `if q.op == 'a' then c else ...`, with no command when none matches

Expressions:

- strings `'a'`, records `{a: e, ...}`, `q{a, b}` for `{a: q.a, b: q.b}`, `{r with a: e}` for `r` with `a` replaced, and
  `{}` the empty record
- `!e`, `e1 && e2`, `e1 || e2`, `e1 != e2` for `!(e1 == e2)`, `if e then e1 else e2`
- options `none`, `some(e)`, `match e with none -> e1 | some x -> e2`, and `e ?? d` for
  `match e with none -> d | some x -> x`
- lists `[e | x <- l, p, ...]`, bags `{| e | x <- b, p, ... |}` and sets `{ e | x <- s, p, ... }` as
  comprehensions: a generator is a flatmap, or a match when it ranges over an option, a condition is an
  `if`, and the result a singleton, except that a last generator `y <- e'` under the result `y` is `e'`
  itself; `{||}` and `∅` are the empty bag and set, and `{|e|}` and `{e}` singletons; `bag(e)`, `set(e)` and `list(e)`
  convert between them and from an option, `list(e)` of a bag or set listing its elements in value order, in
  which records compare by their fields in name order, so that `[p.v | p <- list({| {k: f(x), v: x} | ... |})]`
  sorts by `f(x)`; `+`, `-`, `∪` and `∩` are bag and set union, difference and intersection
- `len(l)`, `size(s)`, `count(b)`, `min(s)` (an option), `words(seps, s)`, `trigrams(s)`,
  `contains(s, t)`, `pad(s)` for `'  ' ++ s ++ ' '`, `e^2` for `e * e`, `fold(l, a, (acc, x) -> e)`
- dictionaries `{:}` (empty), `d[k]` (an option), `d[k := v]`, `d - k`, `values(d)` (a bag), `minkey(d)` (an option),
  and on ordered dictionaries `d[lo .. hi)`, the entries with keys from `lo` up to `hi`, either bound
  left out for none

Indexes, each built from the empty table by its step:

| index | type | step for a row `r` |
|---|---|---|
| `unique_index(a, ...)` | `dict K row` | `d[k(r) := r]`, `k(r)` the row's key, `r.a` for one attribute |
| `bag_index(a)` | `dict A (bag row)` | `d[r.a += {\|r\|}]` |
| `list_index(a)` | `dict A (list row)` | `d[r.a ::= r]`, the rows of a key kept in the table's order |
| `range_index(a)` | ordered `dict A (bag row)` | `d[r.a += {\|r\|}]` |
| `count_index(a, ...)` | `dict K int` | `d[k(r) += 1]` |
| `tri_index(a, pk, seps)` | `dict string (set PK)` | `d[g += {r.pk}]` for each trigram `g` of `pad(w)`, for each word `w` of `r.a` |
| `grid_index(x, y, cs)` | `dict {cx: int, cy: int} (bag row)` | `d[{cx: r.x / cs, cy: r.y / cs} += {\|r\|}]` |

where `d[k += v]` is `d[k := (d[k] ?? 0) + v]`, with `0` and `+` the empty bag or set and union, or zero
and sum, and `d[k -= v]` is `match d[k] with none -> d | some w -> if w - v == 0 then d - k else d[k := w - v]`,
deleting an entry that becomes empty, or zero, which on counts is tested as `w == v`; on lists, `w - [v]` drops
every copy of `v`. `d[k ::= v]` is `d[k := v :: (d[k] ?? [])]`, putting `v` first among the rows of `k`.
`d[k -= v][k' += v']` does both in turn, and `d[k: v ~> v']` is `d[k := (match d[k] with none -> {||} | some w -> w - v) + v']`.
On a trigram index, `shared(qs, d)` maps each key `k` in the buckets of the trigrams `qs` to `{k: k, n: n}`,
with `n` the number of those buckets holding `k`.

## Patterns

| pattern | meaning |
|---|---|
| unique-key check on insert | an insert is guarded by a uniqueness constraint on some attributes |
| unique-key check on update | an update is guarded by a uniqueness constraint on some attributes |
| key on several attributes | a uniqueness constraint covers a combination of attributes, which a lookup gives all of |
| foreign-key check on insert | an insert is guarded by a constraint that an attribute, if set, is the key of a row of another table |
| rejection with a reason | a write that would break a constraint is replaced by an answer saying why, read from the tables |
| point lookup by a unique attribute | a read gives the row, if any, whose unique attribute equals a given value |
| group lookup by an attribute | a read selects the rows whose attribute, not unique, equals a given value |
| range lookup by an attribute | a read selects the rows whose attribute lies between given bounds |
| range lookup with a further condition | a read selects the rows whose attribute lies between given bounds and that satisfy a further condition |
| min lookup by an attribute | a read gives the least value of an attribute over the rows |
| first and last lookup by an attribute | a read gives the first or the last, in the table's order, of the rows whose attribute equals a given value |
| count by an attribute | a read gives the number of rows whose attribute equals a given value |
| count of all rows | a read gives the number of rows |
| nearest lookup by a point | a read selects the rows nearest a given point, among those within a given distance of it |
| fuzzy lookup by a text attribute | a read selects the rows some word of whose text attribute is similar enough to a given text, by shared trigrams |
| substring lookup by a text attribute | a read selects the rows whose text attribute contains a given text |
| join through a foreign key | a read gives, for each row it selects from one table, the rows of another table that refer to it |
| update by a unique attribute | a write changes the row whose unique attribute equals a given value |
| update by an attribute | a write changes the rows whose attribute, not unique, equals a given value |
| delete by a unique attribute | a write removes the row whose unique attribute equals a given value |
| delete by an attribute | a write removes the rows whose attribute, not unique, equals a given value |
| delete by an attribute and a further condition | a write removes the rows whose attribute, not unique, equals a given value and that satisfy a further condition |
| delete by a range of an attribute | a write removes the rows whose attribute lies outside, or inside, given bounds |
| delete with cascade | a delete from a table first deletes the rows of another table that refer to the deleted rows |
| update of referenced rows | a write changes rows of a table another table refers to, keeping the referenced attribute |
| upsert by a unique attribute | a write removes the row whose unique attribute equals a given value, if any, then inserts a new row with that value |
| several indexes on one table | one table is read through more than one index |
| table replaced by its indexes | no read needs the table itself, so only its indexes are stored |

## Examples

| file | inspired by | patterns |
|---|---|---|
| `ProviderRegistry.v` | Keycloak `CachedRealm.java` | unique-key check on insert; unique-key check on update; rejection with a reason; point lookup by a unique attribute; update by a unique attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `AreaRegistry.v` | Home Assistant `area_registry.py` | unique-key check on insert; unique-key check on update; rejection with a reason; point lookup by a unique attribute; group lookup by an attribute; update by a unique attribute; update by an attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `InformerCache.v` | Kubernetes client-go `thread_safe_store.go` | upsert by a unique attribute; point lookup by a unique attribute; group lookup by an attribute; count by an attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `EntityRegistry.v` | Home Assistant `entity_registry.py`, `target.py` | unique-key check on insert; foreign-key check on insert; rejection with a reason; key on several attributes; point lookup by a unique attribute; group lookup by an attribute; join through a foreign key; update by a unique attribute; update by an attribute; update of referenced rows; delete by a unique attribute; delete by an attribute; delete by an attribute and a further condition; delete with cascade; several indexes on one table; table replaced by its indexes |
| `WindowStore.v` | Kafka Streams `InMemoryWindowStore.java` | range lookup by an attribute; range lookup with a further condition; delete by a range of an attribute; table replaced by its indexes |
| `FuzzySearch.v` | Wagtail modelsearch `postgres.py` | upsert by a unique attribute; delete by a unique attribute; fuzzy lookup by a text attribute; several indexes on one table; table replaced by its indexes |
| `UserSearch.v` | Jenkins `CollectionSearchIndex.java` | unique-key check on insert; delete by a unique attribute; point lookup by a unique attribute; group lookup by an attribute; substring lookup by a text attribute; several indexes on one table; table replaced by its indexes |
| `DelayingQueue.v` | Kubernetes client-go `delaying_queue.go` | unique-key check on insert; update by a unique attribute; range lookup by an attribute; delete by a range of an attribute; min lookup by an attribute; several indexes on one table; one index maintained by reading another; table replaced by its indexes |
| `InFlightRequests.v` | Kafka `InFlightRequests.java` | unique-key check on insert; delete by a unique attribute; delete by an attribute; first and last lookup by an attribute; count by an attribute; count of all rows; range lookup by an attribute; several indexes on one table; table replaced by its indexes |
| `MarkerGrid.v` | Leaflet.markercluster `DistanceGrid.js` | unique-key check on insert; delete by a unique attribute; update by a unique attribute; nearest lookup by a point; several indexes on one table; table replaced by its indexes |

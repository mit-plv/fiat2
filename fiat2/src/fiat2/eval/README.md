# Evaluation examples

Programs inspired by real code, each containing standard patterns of data-intensive programming.
They are not transcriptions: each file points to the code that inspired it and says what that code is
for, but the program is ours.

The `*Test.v` files in `constraint/`, `index/` and `pipeline/` are the rules' regression tests and are
not evaluation evidence, since they were written to make the rules fire.

Tables are always lists. A read that does not need order or multiplicity says so with `OBagOfList` or
`OSetOfList`, since order is a demand of a read, not of a table; when no read needs the list, only its
indexes are stored.

## File convention

Each file starts with a header:

```
Inspired by: <repo> <path>:<line> @ <commit>
Motivation:  what the original code is for, and whether it enforces the constraints the example declares
Patterns:    names from the catalogue below
Expected:    what the compiler should do, in words
```

followed by the source program, its annotated program, an `Example` pinning the compiler's output, and a
run: a few queries exercising every operation and its edge cases, with the outputs written by hand and
checked for both the source and the compiled program (`Run.v`).

Each program is a loop over an input list `queries`, each query a record with an `op` tag and its
parameters, dispatching to one read or write; tables start empty, and reads emit their results into an
output location `out`. Experiments scale by the generated queries: the initial adds set the table size.

## Patterns

| pattern | meaning |
|---|---|
| unique-key check on insert | an insert is guarded by a uniqueness constraint on some attributes |
| unique-key check on update | an update is guarded by a uniqueness constraint on some attributes |
| key on several attributes | a uniqueness constraint covers a combination of attributes, which a lookup gives all of |
| foreign-key check on insert | an insert is guarded by a constraint that an attribute, if set, is the key of a row of another table |
| point lookup by a unique attribute | a read selects the rows whose unique attribute equals a given value |
| group lookup by an attribute | a read selects the rows whose attribute, not unique, equals a given value |
| range lookup by an attribute | a read selects the rows whose attribute lies between given bounds |
| min lookup by an attribute | a read gives the least value of an attribute over the rows |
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
| delete by a range of an attribute | a write removes the rows whose attribute lies outside, or inside, given bounds |
| delete with cascade | a delete from a table first deletes the rows of another table that refer to the deleted rows |
| update of referenced rows | a write changes rows of a table another table refers to, keeping the referenced attribute |
| upsert by a unique attribute | a write removes the row whose unique attribute equals a given value, if any, then inserts a new row with that value |
| several indexes on one table | one table is read through more than one index |
| table replaced by its indexes | no read needs the table itself, so only its indexes are stored |

## Examples

| file | inspired by | patterns |
|---|---|---|
| `ProviderRegistry.v` | Keycloak `CachedRealm.java` | unique-key check on insert; unique-key check on update; point lookup by a unique attribute; update by a unique attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `AreaRegistry.v` | Home Assistant `area_registry.py` | unique-key check on insert; unique-key check on update; point lookup by a unique attribute; group lookup by an attribute; update by a unique attribute; update by an attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `InformerCache.v` | Kubernetes client-go `thread_safe_store.go` | upsert by a unique attribute; point lookup by a unique attribute; group lookup by an attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `EntityRegistry.v` | Home Assistant `entity_registry.py` | unique-key check on insert; foreign-key check on insert; key on several attributes; point lookup by a unique attribute; group lookup by an attribute; update by a unique attribute; update by an attribute; delete by a unique attribute; delete by an attribute; delete with cascade; several indexes on one table; table replaced by its indexes |
| `WindowStore.v` | Kafka Streams `InMemoryWindowStore.java` | range lookup by an attribute; delete by a range of an attribute; table replaced by its indexes |
| `FuzzySearch.v` | Wagtail modelsearch `postgres.py` | unique-key check on insert; delete by a unique attribute; fuzzy lookup by a text attribute; table replaced by its indexes |
| `TargetResolution.v` | Home Assistant `target.py` | unique-key check on insert; foreign-key check on insert; group lookup by an attribute; join through a foreign key; update by a unique attribute; update of referenced rows; delete by a unique attribute; several indexes on one table; table replaced by its indexes |
| `UserSearch.v` | Jenkins `CollectionSearchIndex.java` | unique-key check on insert; delete by a unique attribute; point lookup by a unique attribute; substring lookup by a text attribute; several indexes on one table; table replaced by its indexes |
| `DelayingQueue.v` | Kubernetes client-go `delaying_queue.go` | unique-key check on insert; update by a unique attribute; range lookup by an attribute; delete by a range of an attribute; min lookup by an attribute; several indexes on one table; table replaced by its indexes |
| `InFlightRequests.v` | Kafka `InFlightRequests.java` | unique-key check on insert; delete by a unique attribute; delete by an attribute; count by an attribute; count of all rows; several indexes on one table; table replaced by its indexes |
| `MarkerGrid.v` | Leaflet.markercluster `DistanceGrid.js` | unique-key check on insert; delete by a unique attribute; update by a unique attribute; nearest lookup by a point; several indexes on one table; table replaced by its indexes |

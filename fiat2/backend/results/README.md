# Results

The timings of `sh bench/run_all.sh` with default options, at commit 9b1a2af on an Apple M2 Max (each example's `.txt` gives the commit, compiler and machine). Each example runs on a read-heavy and a write-heavy mix: n rows set up, then m = 10,000 operations, for n from 1,000 doubling to 512,000. A program stops growing once one run of it takes over 60 s, so the source has only the smallest sizes and some baselines stop early.

Setup and operations are reported separately. Since m is fixed, a run's total at large n is mostly setup and hides the operations.

## Summary

Ratios are the baseline's time over the target's: above 1× the target is faster. The ops columns give n = 1k → the largest n both programs reached. Growth is k in time per op ∝ n^k, fitted over all sizes on the read mix (target / baseline). Ratios at a single size vary by about ±15% between neighbouring sizes, so the trend means more than any one value.

| example | indexes | ops, read | ops, write | setup | growth k, read |
|---|---|---|---|---|---|
| ProviderRegistry | unique id, unique alias | 147× → 10,479× (64k) | 165× → 6,078× (32k) | 6× → 270× | 0.26 / 1.30 |
| InFlightRequests | unique id, list by node, count by node, count, range by deadline | 2.8× → 1,143× | 1.2× → 185× | 0.45–0.59× | 0.48 / 1.41 |
| UserSearch | unique id, trigrams of name, dict by name | 4.5× → 4.6× (32k) | 3.9× → 4.2× (64k) | 0.04–0.05× | 1.19 / 1.20 |
| InformerCache | unique key, dict by namespace, count by namespace | 8.3× → 3.2× | 1.8× → 0.98× | 0.72–0.96× | 0.37 / 0.21 |
| EntityRegistry | unique and dict indexes on three tables | 1.4× → 2.4× | 0.91× → 1.35× | 0.64–0.90× | 0.29 / 0.35 |
| WindowStore | nested by start, then key | 1.4× → 1.3× (peak 1.8×) | 1.3× → 1.4× (peak 1.9×) | 0.98–1.24× | 1.03 / 1.02 |
| AreaRegistry | unique id, unique name, dict by floor | 1.25× → 1.25× | 0.88× → 0.78× (0.78–1.15×) | 0.97–1.15× | 0.29 / 0.29 |
| FuzzySearch | unique id, trigrams of title | 0.97× → 0.77× (128k) | 1.06× → 0.77× (256k) | 1.45× → 1.12× | 1.16 / 1.10 |
| MarkerGrid | unique id, grid on x, y | 0.31× → 1.07× | 0.55× → 0.96× | 0.63–0.88× | 0.19 / 0.38 |
| DelayingQueue | unique item, range by ready time | 0.44× → 0.27× | 0.66× → 0.31× | 0.24–0.55× | 0.23 / 0.17 |

No target is in a worse complexity class than its baseline.
- Where both scan, per op (UserSearch, FuzzySearch, WindowStore), the fitted k agree within 0.06.
- Elsewhere both are O(log n) per op. A k of 0.2–0.4 over this range, against about 0.1 for log n alone, comes from cache misses, so differences there reflect how many tree nodes an operation touches.
- The large wins are the asymptotic gaps the indexes were chosen for.

## The gaps

The per-operation numbers below come from a one-off probe that times each operation kind on one workload, with its allocation in words. Some also time hand-edited copies of the target with one change each.
- *Measured* marks explanations backed by the probe.
- *From the code* marks explanations read off the programs.

Three causes recur:
- **The indexes trade writes for reads.** The target keeps an index for each read it speeds up, which the original may answer by a scan. Each write maintains all of them.
- **Buckets hold rows.** The target's dictionary indexes keep whole rows in each bucket, where the originals keep ids. A read by bucket then returns its rows without a lookup each. A write must rewrite the bucket whenever the row changes, even if its bucket key does not, and compares whole rows there.
- **The trees are immutable.** Every structure is an OCaml `Map` or `Set`, which copies the path to each change, against the originals' mutable heaps and arrays.

### ProviderRegistry, InFlightRequests: asymptotic wins

*From the code; consistent with k.* The originals spend time linear in the table per operation, where the target looks up an index:
- ProviderRegistry's original invalidates its cache of two maps on every write and rebuilds it, in one pass over the rows, at the next read. Its alias check scans the rows.
- InFlightRequests' original finds the requests past their deadline by scanning every request. At n = 256k on the write mix, InFlightRequests' timed_out takes 3.3 µs against the baseline's 3,074 µs (*measured*).

InFlightRequests' setup is half the baseline's speed: 2.55 against 1.20 µs per row at 256k (*measured*). Each add maintains five indexes, where the original maintains a map of per-node lists, a count and the set of ids. Its other writes cost 2–4× for the same reason: complete_next takes 5.9 against 1.9 µs.

### UserSearch: setup for search

*Measured, n = 16k, write mix.*
- An add takes 8.2 µs against 0.60, and setup 11.5 against 0.45 µs per row (25×). Each add inserts the name's trigrams into the trigram index, a dozen or so tree updates. The original only adds the user to a map.
- In exchange, a find by name takes 0.45 µs against 1,189 (the original scans), and a suggestion 814 µs against 4,160.

### InformerCache: three indexes, buckets of rows

*Measured, n = 512k, write mix.*
- count and by_namespace take 0.30–0.35 µs against 13–25 µs: they read the count index and the namespace's bucket of rows, where the original lists the namespace's keys and looks each one up.
- An update takes 6.3 µs against 2.1. It writes the unique index, takes the old row out of its namespace bucket and puts the new one in, and decrements and increments the namespace's count. The workload never moves an object to another namespace, so the original writes only its map. Touching each index once when the namespace is unchanged brings the update to 5.2 µs. The rest is keeping rows in the buckets.
- With three indexes to maintain, the target's writes grow faster with n than the original's single map write. So the read ratio falls from 8.3× to 3.2× and the write ratio reaches parity at large n.

### EntityRegistry, AreaRegistry: buckets of rows

*Measured, n = 256k, write mix.* Both keep the original's number of indexes, but with rows in the buckets.
- Reads by bucket are 2–3× faster:
  - EntityRegistry: by_area 3.8 against 8.5 µs, by_device 1.5 against 4.1, target_area 22 against 49.
  - AreaRegistry: by_floor 2.8 against 9.7 µs.
- Writes cost 1.0–1.3× more:
  - EntityRegistry: create 9.0 against 7.0 µs, update 14.0 against 10.9.
  - AreaRegistry: update 7.6 against 6.4.
- Bulk writes cost more:
  - EntityRegistry's device_removed takes 58 against 27 µs. The list of the device's entries to remove is built once per index, five times, because the ShareLookups cleanup shares only lookups.
  - area_removed takes 130 against 85, and AreaRegistry's floor_removed 41 against 34.
- Setup follows the create cost: EntityRegistry 6.3 against 4.4 µs per row.

### WindowStore

*From the code.* The target is faster at every size, so there is no gap to explain. Its nested index, by start, then by key, has the same shape as the original's segments. The 1.3–1.9× is in constant factors, not traced.

### FuzzySearch: the generated search

*Measured, n = 64k, read mix.*
- Saves and removes are 20–30% faster than the original's. The whole gap is in the search: 5.4–5.6 ms against 4.59.
- The search counts, for each candidate id, the query trigrams whose buckets contain it. The trigram rule keeps these counts as `{k, n}` records holding the id as well as the count, because a dictionary can be read only by its values (`count_keys`, `src/fiat2/index/TrigramIndex.v:572`). The generated code also turns each bucket and the count map into lists before folding them.
- The map of counts grows with n, so at large n it outlives the minor heap and is promoted: 226M words promoted against 128M, and 30 major collections against 17. That is why the ratio falls with n. At n = 4k it is 3M against 2M words.

Changes to a hand-edited copy, one at a time:

| change | search |
|---|---|
| as generated | 5.4–5.6 ms |
| fold the buckets directly | 5.3–5.4 ms |
| fold the count map directly | 5.2 ms |
| count with ints, without the key in the value | 4.57–4.64 ms (parity) |

### MarkerGrid: a fixed cost per near query

*Measured.*
- A near query takes 1.48 µs and 910 words against 0.35 µs and 63 words at n = 1k. At 512k it takes 4.02 against 3.99 µs.
- The program, and so the target, makes three passes over the about 40 markers in the four cells: those within the radius, their least distance, then those at it. Each pass builds a bag by unions of one-element maps.
- The original keeps the closest markers in one pass. This cost does not grow with n, so it dominates at small n and is lost in the cell lookups at large n.

### DelayingQueue: a mutable heap against two trees

*Measured, n = 512k, read mix.*
- An add takes 2.46 µs and 319 words against 0.84 µs and 128. A tick takes 2.67 µs and 649 words against 0.92 µs and 88.
- The original keeps a mutable binary heap whose entries know their own positions, beside a map from item to entry. A new item costs a map insert and, on average, a constant number of swaps. An earlier ready time moves its entry up in place.
- The target keeps two immutable trees, the unique index and the ranged index with a bag of rows per ready time. An add updates both, and a tick splits the ranged index.
- About 20% of the target's time is redundant:
  - A re-add with no earlier ready time still takes the row out of both indexes and puts it back unchanged, because the program writes `sooner(w)` unconditionally. Skipping that write saves 20% of an add.
  - A tick computes the range up to now twice and the rest by a third split. One split saves 20% of a tick.
  - Sorting the ready rows before removing them, and the add's second lookup for the key check, cost about 5% each or less.
- With all of these removed, the target still takes 2.15 µs per add and 1.81 per tick, so 2–2.5× is the structure. The framework has no heap index, and the ranged index is the closest correct one. The gap widens with n because each operation touches about twice as many tree nodes.

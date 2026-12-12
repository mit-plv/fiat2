# Results

The timings of `sh bench/run_all.sh` with default options, at commit 9b1a2af, or e774df0 for InFlightRequests, f68d0a3 for DelayingQueue and 345b2c9 for UserSearch, EntityRegistry, AreaRegistry and FuzzySearch, on an Apple M2 Max (each example's `.txt` gives the commit, compiler and machine). Each example runs on a read-heavy and a write-heavy mix: n rows set up, then m = 10,000 operations, for n from 1,000 doubling to 512,000. A program stops growing once one run of it takes over 60 s, so the source has only the smallest sizes and some baselines stop early.

Setup and operations are reported separately. Since m is fixed, a run's total at large n is mostly setup and hides the operations.

## Summary

Ratios are the baseline's time over the target's: above 1× the target is faster. The ops columns give n = 1k → the largest n both programs reached. Growth is k in time per op ∝ n^k, fitted over all sizes on the read mix (target / baseline). Ratios at a single size vary by about ±15% between neighbouring sizes, so the trend means more than any one value.

| example | indexes | ops, read | ops, write | setup | growth k, read |
|---|---|---|---|---|---|
| ProviderRegistry | unique id, unique alias | 147× → 10,479× (64k) | 165× → 6,078× (32k) | 6× → 270× | 0.26 / 1.30 |
| InFlightRequests | unique id, list by node, count by node, count, range by deadline | 5.2× → 2,554× | 1.4× → 392× | 0.46–0.61× | 0.30 / 1.26 |
| UserSearch | unique id, trigrams of name, dict by name | 4.5× → 4.6× (32k) | 3.1× → 4.5× (64k) | 0.04–0.05× | 1.21 / 1.23 |
| InformerCache | unique key, dict by namespace, count by namespace | 8.3× → 3.2× | 1.8× → 0.98× | 0.72–0.96× | 0.37 / 0.21 |
| EntityRegistry | unique and dict indexes on three tables | 1.5× → 2.3× | 0.92× → 1.33× | 0.64–0.91× | 0.27 / 0.32 |
| WindowStore | nested by start, then key | 1.4× → 1.3× (peak 1.8×) | 1.3× → 1.4× (peak 1.9×) | 0.98–1.24× | 1.03 / 1.02 |
| AreaRegistry | unique id, unique name, dict by floor | 1.28× → 1.27× | 0.88× → 0.82× (0.72–1.19×) | 0.97–1.15× | 0.27 / 0.27 |
| FuzzySearch | unique id, trigrams of title | 0.98× → 0.77× (128k) | 1.14× → 0.75× (256k) | 1.50× → 1.15× | 1.21 / 1.15 |
| MarkerGrid | unique id, grid on x, y | 0.31× → 1.07× | 0.55× → 0.96× | 0.63–0.88× | 0.19 / 0.38 |
| DelayingQueue | unique item, range by ready time, min ready time | 0.53× → 0.37× | 0.65× → 0.42× | 0.30–0.66× | 0.25 / 0.21 |

No target is in a worse complexity class than its baseline.
- Where both scan, per op (UserSearch, FuzzySearch, WindowStore), the fitted k agree within 0.06.
- Elsewhere both are O(log n) per op. A k of 0.2–0.4 over this range, against about 0.1 for log n alone, comes from cache misses, so differences there reflect how many tree nodes an operation touches.
- The large wins are the asymptotic gaps the indexes were chosen for.

## The gaps

Three causes recur:
- **The indexes trade writes for reads.** The target keeps an index for each read it speeds up, which the original may answer by a scan. Each write maintains all of them (InFlightRequests, UserSearch, InformerCache).
- **Buckets hold rows.** The target's dictionary indexes keep whole rows in each bucket, where the originals keep ids. A read by bucket then returns its rows without a lookup each. A write must rewrite the bucket whenever the row changes, even if its bucket key does not (InformerCache, EntityRegistry, AreaRegistry).
- **The trees are immutable.** Every structure is an OCaml `Map` or `Set`, which copies the path to each change, against the originals' mutable heaps and arrays (DelayingQueue, whose original is a mutable binary heap).

Two gaps are in the generated code:
- FuzzySearch's search keeps its counts per candidate as records holding the id as well as the count, because a dictionary can be read only by its values (`count_keys`, `src/fiat2/index/TrigramIndex.v:572`). The map of counts grows with n and is promoted out of the minor heap, so the ratio falls with n.
- MarkerGrid's near query makes three passes over the nearby markers, as the program does, where the original makes one. This cost does not grow with n, so it dominates at small n only.

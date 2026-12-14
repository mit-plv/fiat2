# Results

The timings of `sh bench/run_all.sh` with default options, at commit 82e7006, on an Apple M2 Max (each example's `.txt` gives the commit, compiler and machine). The "(modified)" in nine of them is a comment in `bench/run_all.sh`, edited during the run; the script is not part of the timed code. Each example runs at a 50% read share: n rows set up, then m = 10,000 operations, half of them reads, for n from 1,000 doubling to 512,000. A program stops growing once one run of it takes over 60 s, so the source has only the smallest sizes and some baselines stop early.

Setup and operations are reported separately. Since m is fixed, a run's total at large n is mostly setup and hides the operations.

**Why 50% reads.** An index makes reads cheaper at the cost of writes, so the read share shifts the constant factor between the target and the baseline. In the three examples that keep several indexes on one table (InformerCache, EntityRegistry, AreaRegistry), it changes the ratio 2–9× between 5% and 95% reads, and flips which program wins. In the others, the share changes only the size of an asymptotic gap, or little at all; it never changes a complexity class (see [the read share](#the-read-share)). We fix one neutral share for every example rather than pick one per example, which could favour the target. 50% is also YCSB's update-heavy workload A.

## Summary

Ratios are the baseline's time over the target's: above 1× the target is faster. The ops column gives n = 1k → the largest n both programs reached. Growth is k in time per op ∝ n^k, fitted over all sizes (target / baseline). Ratios at a single size vary by about ±15% between neighbouring sizes, so the trend means more than any one value.

| example | indexes | ops | setup | growth k |
|---|---|---|---|---|
| ProviderRegistry | unique id, unique alias | 193× → 7,549× (32k) | 6.2× → 152× | 0.26 / 1.27 |
| InFlightRequests | unique id, list by node, count by node, count, range by deadline | 2.2× → 753× | 0.47–0.63× | 0.31 / 1.22 |
| UserSearch | unique id, trigrams of name, dict by name | 3.3× → 4.7× (64k; peak 5.6×) | 0.04–0.05× | 1.22 / 1.23 |
| InformerCache | unique key, dict by namespace, count by namespace | 3.7× → 1.56× | 0.72–0.95× | 0.36 / 0.22 |
| EntityRegistry | unique and dict indexes on three tables | 1.04× → 1.50× | 0.64–0.92× | 0.28 / 0.31 |
| WindowStore | nested by start, then key | 1.32× → 1.40× (peak 1.85×) | 0.97–1.25× | 1.00 / 1.00 |
| AreaRegistry | unique id, unique name, dict by floor | 0.92× → 0.84× (0.80–1.19×) | 0.98–1.15× | 0.29 / 0.29 |
| FuzzySearch | unique id, trigrams of title | 1.04× → 0.77× (128k) | 1.46× → 1.16× | 1.14 / 1.08 |
| MarkerGrid | unique id, grid on x, y | 0.36× → 0.94× | 0.64–0.87× | 0.18 / 0.33 |
| DelayingQueue | unique item, range by ready time, min ready time | 0.54× → 0.38× | 0.30–0.66× | 0.25 / 0.22 |

Against the source, the target is 13× faster on WindowStore at 512k, and 167× to 37,632× faster on the others at the largest n the source finished (1k or 2k).

No target is in a worse complexity class than its baseline.
- Where both scan, per op (UserSearch, FuzzySearch, WindowStore), the fitted k agree within 0.06.
- Elsewhere both are O(log n) per op. A k of 0.2–0.4 over this range, against about 0.1 for log n alone, comes from cache misses: between 16k and 512k the heaps grow from tens to hundreds of MB and leave the caches. How fast an operation's misses grow depends on how it reaches memory (tree depth, nested or flat maps, rows in buckets, rows scattered over the heap), not on its complexity class, so the ratio drifts over this range. Past it, the ratio stops drifting and stays within a band with no trend ([large n](#large-n)), so k over 1k–512k measures this transition, not the complexity.
- The large wins are the asymptotic gaps the indexes were chosen for.

## The gaps

Three causes recur:
- **The indexes trade writes for reads.** The target keeps an index for each read it speeds up, which the original may answer by a scan. Each write maintains all of them (InFlightRequests, UserSearch, InformerCache).
- **Buckets hold rows.** The target's dictionary indexes keep whole rows in each bucket, where the originals keep ids. A read by bucket then returns its rows without a lookup each. A write must rewrite the bucket whenever the row changes, even if its bucket key does not (InformerCache, EntityRegistry, AreaRegistry).
- **The trees are immutable.** Every structure is an OCaml `Map` or `Set`, which copies the path to each change, against the originals' mutable heaps and arrays (DelayingQueue, whose original is a mutable binary heap).

Two gaps are in the generated code:
- FuzzySearch's search keeps its counts per candidate as records holding the id as well as the count, because a dictionary can be read only by its values (`count_keys`, `src/fiat2/index/TrigramIndex.v:572`). The map of counts grows with n and is promoted out of the minor heap, so the ratio falls with n.
- MarkerGrid's near query makes three passes over the nearby markers, as the program does, where the original makes one. This cost does not grow with n, so it dominates at small n only. The ratio's rise up to 512k also comes from the baseline's cache misses: its cells link to markers scattered over the heap, so its near query slows as the heap outgrows the cache (adding the setup in cell order halves its time at 512k).

## Supplementary

### Large n

`large/` times the target and the baseline of the O(log n) examples whose ratio drifts up to 512k, at 50% reads from n = 256k doubling to 4M (8M for MarkerGrid), at commit f88f84e. EntityRegistry stops at 2M: the harness overflows the stack building the 4M run. The ops ratio:

| example | 1k → 512k (main run) | 1M | 2M | 4M |
|---|---|---|---|---|
| InformerCache | 3.7× → 1.52× | 1.29× | 2.19× | 1.63× |
| EntityRegistry | 1.04× → 1.50× | 1.15× | 1.38× | — |
| AreaRegistry | 0.92× → 0.84× | 0.73× | 0.95× | 0.83× |
| MarkerGrid | 0.36× → 0.94× | 0.93× | 1.18× | 1.12× (8M: 0.95×) |
| DelayingQueue | 0.54× → 0.38× | 0.46× | 0.43× | 0.57× |

Past 512k none of the ratios keeps drifting. A single size varies by 20–40% from its neighbours, though the samples at one size agree within a few percent, so the band means more than any one value.

### The read share

`ratios/` times the target and the baseline at read shares 95, 75, 50, 25 and 5 (`sh bench/run_ratios.sh`), at commit db6ae3b, or f68d0a3 for DelayingQueue. Each kind of read and of write keeps its share among the reads and among the writes. The ops ratio at the largest n both programs reached:

| example | 5% | 50% | 95% |
|---|---|---|---|
| ProviderRegistry | 965× | 7,720× | 3,750× |
| InFlightRequests | 44× | 804× | 6,440× |
| UserSearch | 3.9× | 4.8× | 4.9× |
| InformerCache | 0.70× | 1.5× | 6.4× |
| EntityRegistry | 0.95× | 1.5× | 2.6× |
| WindowStore | 1.3× | 1.4× | 1.3× |
| AreaRegistry | 0.71× | 0.88× | 1.5× |
| FuzzySearch | 0.85× | 0.79× | 0.77× |
| MarkerGrid | 0.96× | 0.96× | 1.0× |
| DelayingQueue | 0.42× | 0.38× | 0.37× |

At 50%, these agree with the main run within 0.90–1.12× at every size.

### Read-heavy and write-heavy mixes

`mixes/` times all three programs on each example's read-heavy and write-heavy scenario mix (`sh bench/run_mixes.sh <example>`), at commit 9b1a2af, or e774df0 for InFlightRequests, f68d0a3 for DelayingQueue and 345b2c9 for UserSearch, EntityRegistry, AreaRegistry and FuzzySearch. Columns as in the summary; growth is on the read mix.

| example | ops, read | ops, write | setup | growth k, read |
|---|---|---|---|---|
| ProviderRegistry | 147× → 10,479× (64k) | 165× → 6,078× (32k) | 6× → 270× | 0.26 / 1.30 |
| InFlightRequests | 5.2× → 2,554× | 1.4× → 392× | 0.46–0.61× | 0.30 / 1.26 |
| UserSearch | 4.5× → 4.6× (32k) | 3.1× → 4.5× (64k) | 0.04–0.05× | 1.21 / 1.23 |
| InformerCache | 8.3× → 3.2× | 1.8× → 0.98× | 0.72–0.96× | 0.37 / 0.21 |
| EntityRegistry | 1.5× → 2.3× | 0.92× → 1.33× | 0.64–0.91× | 0.27 / 0.32 |
| WindowStore | 1.4× → 1.3× (peak 1.8×) | 1.3× → 1.4× (peak 1.9×) | 0.98–1.24× | 1.03 / 1.02 |
| AreaRegistry | 1.28× → 1.27× | 0.88× → 0.82× (0.72–1.19×) | 0.97–1.15× | 0.27 / 0.27 |
| FuzzySearch | 0.98× → 0.77× (128k) | 1.14× → 0.75× (256k) | 1.50× → 1.15× | 1.21 / 1.15 |
| MarkerGrid | 0.31× → 1.07× | 0.55× → 0.96× | 0.63–0.88× | 0.19 / 0.38 |
| DelayingQueue | 0.53× → 0.37× | 0.65× → 0.42× | 0.30–0.66× | 0.25 / 0.21 |

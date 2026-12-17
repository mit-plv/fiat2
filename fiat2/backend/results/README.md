# Results

The timings of `sh bench/run_all.sh` with default options, at commits d760bc7 to 231b417, which differ only in the results, their READMEs, and the baselines of UserSearch and ProviderRegistry, both rerun at ef51d3a, and of WindowStore, rerun at 231b417, on an Apple M2 Max (each example's `.txt` gives the commit, compiler and machine). Four examples were rerun after disturbances outside the process had slowed some samples. Each example runs at a 50% read share: n rows set up, then m = 10,000 operations, half of them reads, for n from 1,000 to 12,000 in steps of 1,000. At each size, each program runs once untimed, then is sampled on successive seeds until the 95% confidence intervals of its means are within 5% of them, or 30 samples. A program stops growing once one run of it takes over 60 s, so the source has only the smallest sizes.

The setup only brings the table to n rows, and the operations' writes keep it at about n, so the time per operation is the cost at that size. The setup is reported separately; it runs on a growing table, so its cost per row is not an operation's.

**Why 50% reads.** An index makes reads cheaper at the cost of writes, so the read share shifts the constant factor between the target and the baseline. In the three examples that keep several indexes on one table (InformerCache, EntityRegistry, AreaRegistry), it changes the ratio 1.8–23× between 5% and 95% reads, and flips which program wins (see [the read share](#the-read-share)). We fix one neutral share for every example rather than pick one per example, which could favour the target. 50% is also YCSB's update-heavy workload A.

**Why up to 12,000 rows.** In OCaml the major GC runs in slices between the operations, marking and then sweeping the heap. Marking chases pointers and misses the cache, so operations run slower while it does. Once a cycle takes longer than the m operations, which it does past about 16k rows, a window of m operations falls in one phase, and which one depends on where setup left the cycle. The time per op then jumps between neighbouring sizes and splits into two clusters at one size, whatever the program. Up to 12k a window spans whole cycles, so the GC's cost is averaged in. The untimed run is for the same reason: the first run in a process, or after a change of size, grows the heap and does about 28% more instructions per op than the runs after it. 12k rows is also a realistic size for an in-memory collection.

`plot/` draws the figures from these files: `python3 plot/linear.py . <out>` the time per operation of the target and the baseline and their ratio, and `python3 plot/shares.py ratios <out>` the ratio at each read share. It needs matplotlib.

## Summary

Ratios are the baseline's time over the target's: above 1× the target is faster. The ops column gives n = 1k → 12k. Growth is k in time per op ∝ n^k, fitted over all sizes (target / baseline).

| example | indexes | ops | setup | growth k |
|---|---|---|---|---|
| ProviderRegistry | unique id, unique alias | 190× → 2,406× | 6.4× → 72× | 0.24 / 1.26 |
| InFlightRequests | unique id, list by node, count by node, count, range by deadline | 2.3× → 15× | 0.48–0.61× | 0.27 / 1.06 |
| UserSearch | unique id, trigrams of name, dict by name | 2.00× → 1.91× (1.91–2.24×) | 0.04–0.05× | 1.05 / 1.02 |
| InformerCache | unique key, dict by namespace, count by namespace | 3.7× → 2.5× | 0.71–0.96× | 0.29 / 0.15 |
| WindowStore | nested by start, then key | 1.05× → 1.16× (1.04–1.18×) | 0.94–1.25× | 0.87 / 0.93 |
| EntityRegistry | unique and dict indexes on three tables | 1.03× → 1.07× (1.02–1.10×) | 0.75–0.93× | 0.27 / 0.29 |
| AreaRegistry | unique id, unique name, dict by floor | 0.93× → 0.96× (0.93–1.04×) | 0.97–1.20× | 0.26 / 0.28 |
| FuzzySearch | unique id, trigrams of title | 1.06× → 0.89× | 1.48× → 1.28× | 1.01 / 0.94 |
| DelayingQueue | unique item, range by ready time, min ready time | 0.53× → 0.46× (0.42–0.53×) | 0.51–0.64× | 0.24 / 0.15 |
| MarkerGrid | unique id, grid on x, y | 0.36× → 0.48× | 0.71–0.88× | 0.11 / 0.22 |

Against the source, the target is 9.4× faster on WindowStore at 12k, and 171× to 38,480× faster on the others at the largest n the source finished (1k or 2k).

No target is in a worse complexity class than its baseline.
- Where both scan, per op (UserSearch, FuzzySearch, WindowStore), the fitted k agree within 0.2.
- Elsewhere both are O(log n) per op, and k is 0.1–0.3. Over this range the growth is mostly in the instructions per op: from 1k to 12k the instructions per cycle fall only 5–15%, so the caches play little part.
- The large wins are the asymptotic gaps the indexes were chosen for.

## The gaps

Three causes recur:
- **The indexes trade writes for reads.** The target keeps an index for each read it speeds up, which the original may answer by a scan. Each write maintains all of them (InFlightRequests, UserSearch, InformerCache).
- **Buckets hold rows.** The target's dictionary indexes keep whole rows in each bucket, where the originals keep ids. A read by bucket then returns its rows without a lookup each. A write must rewrite the bucket whenever the row changes, even if its bucket key does not (InformerCache, EntityRegistry, AreaRegistry).
- **The trees are immutable.** Every structure is an OCaml `Map` or `Set`, which copies the path to each change, against the originals' mutable heaps and arrays (DelayingQueue, whose original is a mutable binary heap).

UserSearch's target tests only the names containing all of the token's trigrams, where the baseline, like the original, tests every name. Both grow linearly, as the trigrams' buckets do.

InformerCache's ratio falls with n because of how its reads scale. The workload has one namespace per 50 rows. The target's read by namespace finds the namespace's bucket in a map of n/50 entries, whose depth grows by about 80% from 1k to 12k. The baseline finds the namespace's 50 ids, then looks up each in a map of n rows, whose depth grows by about 35%. The baseline's instructions per op fall from 3.96× the target's to 2.85×.

Two gaps are in the generated code:
- FuzzySearch's search keeps its counts per candidate as records holding the id as well as the count, because a dictionary can be read only by its values (`count_keys`, `src/fiat2/index/TrigramIndex.v:572`). The map of counts grows with n and is promoted out of the minor heap, so the ratio falls with n.
- MarkerGrid's near query makes three passes over the nearby markers, as the program does, where the original makes one. This cost does not grow with n, so it weighs most at small n.

## The read share

`ratios/` times the target and the baseline at read shares 95, 75, 50, 25 and 5 (`sh bench/run_ratios.sh`), at commit da0c9c4, ProviderRegistry and UserSearch at ef51d3a, and WindowStore at 231b417. Each kind of read and of write keeps its share among the reads and among the writes. The ops ratio at 12k:

| example | 5% | 25% | 50% | 75% | 95% |
|---|---|---|---|---|---|
| ProviderRegistry | 383× | 1,450× | 2,440× | 2,780× | 1,350× |
| InFlightRequests | 1.4× | 6.1× | 16× | 41× | 117× |
| UserSearch | 1.20× | 1.76× | 1.91× | 2.00× | 1.97× |
| InformerCache | 0.64× | 1.29× | 2.5× | 5.9× | 14.5× |
| WindowStore | 1.13× | 1.12× | 1.16× | 1.19× | 1.13× |
| EntityRegistry | 0.78× | 0.89× | 1.08× | 1.44× | 1.93× |
| AreaRegistry | 0.90× | 0.95× | 0.95× | 1.11× | 1.66× |
| FuzzySearch | 1.01× | 0.91× | 0.87× | 0.87× | 0.86× |
| DelayingQueue | 0.58× | 0.52× | 0.47× | 0.43× | 0.47× |
| MarkerGrid | 0.82× | 0.60× | 0.47× | 0.38× | 0.34× |

At 50%, these agree with the main run within 0.95–1.04× at every size, except ProviderRegistry's at 6k, 1.11×, where all of the target's samples in the sweep were slower (558 ns per op against 499 ns).

At 95% reads, AreaRegistry's and DelayingQueue's ratios jump between neighbouring sizes, the same at every rerun. Only one operation in twenty writes, so little is promoted, and one major GC cycle spans many windows of m operations even at these sizes; each window then pays for whichever phase setup left the cycle in. Without collections (`OCAMLRUNPARAM=s=64M`, a minor heap the window never fills), DelayingQueue's target takes 68–74 ns per op from 6k to 10k, against 85–161 ns with them. The conclusions hold at every size: AreaRegistry's 95% ratio stays above its other shares', and DelayingQueue's ratio stays below 1 at every share.

# backend

Compiles the examples' source and compiled programs to OCaml.

- `extracted/`: the OCaml extracted by `src/fiat2/backend/Extract.v` (the syntax, the examples, the typechecker and the interpreter), written by `make` at the root and not committed.
- `gen/`: the code generator, which writes each example's programs and their conversion modules from the extracted ones. It represents each bag, set and dictionary as an OCaml `Map` or `Set`, by one rule: a bag or set that is computed only to be iterated, by a flatmap, a sort, an aggregate or a conversion to a set, is a list of its elements instead, a bag's each as often as it counts. An insert whose value looks up the same key in the same dictionary is one `Map.update`, walking the map once, as is a match on a lookup that deletes or replaces that entry; taking one element from a bag is a decrement, and a comparison with an empty collection is `is_empty`.
- `rt/`: the runtime helpers the generated programs call.
- `generated/`: the generated programs, each only its types, `init` and `step` over native OCaml values.
- `conv/`: the generated conversions between each program's queries and answers and the extracted Rocq values, used only for checking.
- `workload/`: seeded random query streams for each example, with `show` printing one's statistics and whether the source and target answer it alike.
- `baseline/`: each example's original design, written by hand on the same representations, with the same query and answer types.
- `bench/`: times each example's source, target and baseline on the same workloads, the setup and the operations separately, sampling each, after one untimed run, on successive seeds until the means' 95% confidence intervals are tight, and doubling the table size until a program exceeds a time limit; writes one CSV row per sample.
- `results/`: the timings, one CSV per example at a 50% read share, with the commit, compiler and machine they came from, and as supplementary material the sweep of read shares in `ratios/` and the read-heavy and write-heavy mixes in `mixes/`; its README summarizes them and the causes of the gaps between target and baseline.
- `check/`: compares the generated programs' and the baselines' answers with the ones the Rocq examples pin, and on random workloads with the extracted interpreter's runs of the source and the target.

Build with `make` at the root, then `dune build` here, which regenerates, formats and promotes `generated/` and `conv/`; check with `dune exec ./check/check.exe`.
Time an example at a 50% read share into `results/` with `sh bench/run.sh <example> [options]`, e.g. `sh bench/run.sh provider_registry -limit 600` (`./_build/default/bench/bench.exe -help` lists the options), or every example with `sh bench/run_all.sh [options]`. `-mix` takes the read-heavy or write-heavy scenario mix, or a read share in percent, keeping each kind's mean share of the two mixes among the reads and among the writes. `sh bench/run_mixes.sh <example> [options]` times an example on both scenario mixes into `results/mixes/`; `sh bench/run_ratios.sh [options]` times the target and baseline of every example at read shares 95, 75, 50, 25 and 5 into `results/ratios/`. `sh bench/run_linear.sh [options]` times the target and baseline of every example on 32 evenly spaced sizes (`-step`) into `results/linear/`.

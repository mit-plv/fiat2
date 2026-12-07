# backend

Compiles the examples' source and compiled programs to OCaml.

- `extracted/`: the OCaml extracted by `src/fiat2/backend/Extract.v` (the syntax, the examples, the typechecker and the interpreter), written by `make` at the root and not committed.
- `gen/`: the code generator, which writes each example's programs and their conversion modules from the extracted ones. It implements each operation directly on OCaml's `Map` and `Set`, fusing only a flatmap over a dictionary's values into a fold over its entries, so as not to build the bag of values, which compares them as keys.
- `rt/`: the runtime helpers the generated programs call.
- `generated/`: the generated programs, each only its types, `init` and `step` over native OCaml values.
- `conv/`: the generated conversions between each program's queries and answers and the extracted Rocq values, used only for checking.
- `workload/`: seeded random query streams for each example, with `show` printing one's statistics and whether the source and target answer it alike.
- `baseline/`: each example's original design, written by hand on the same representations, with the same query and answer types.
- `bench/`: times each example's source, target and baseline on the same workloads, the setup and the operations separately, sampling each on successive seeds until the means' 95% confidence intervals are tight, and doubling the table size until a program exceeds a time limit; writes one CSV row per sample.
- `results/`: the timings, one CSV per example and mix, with the commit, compiler and machine they came from.
- `check/`: compares the generated programs' and the baselines' answers with the ones the Rocq examples pin, and on random workloads with the extracted interpreter's runs of the source and the target; separately, `primitives` checks the runtime operations no example runs in full, such as range delete, against their definitions.

Build with `make` at the root, then `dune build` here, which regenerates, formats and promotes `generated/` and `conv/`; check with `dune exec ./check/check.exe` and `dune exec ./check/primitives.exe`.
Time an example into `results/` with `sh bench/run.sh <example> [options]`, e.g. `sh bench/run.sh provider_registry -limit 600` (`./_build/default/bench/bench.exe -help` lists the options).

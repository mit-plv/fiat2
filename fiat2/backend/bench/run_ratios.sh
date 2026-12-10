#!/bin/sh
# Times the target and the baseline of every example at read shares 95, 75, 50, 25 and 5 percent (see
# workload/ratio.ml) into results/ratios/, with the commit, compiler and machine in results/ratios/<example>.txt.
# Usage, from backend/: sh bench/run_ratios.sh [bench options]
set -e
mkdir -p results/ratios
dune build --profile release ./bench/bench.exe
for ex in provider_registry in_flight_requests user_search informer_cache entity_registry window_store \
          area_registry marker_grid fuzzy_search delaying_queue; do
  {
    echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "commit: $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- . ':!results' || echo ' (modified)')"
    echo "ocaml: $(ocamlopt -version)"
    echo "machine: $(sysctl -n hw.model 2>/dev/null) $(sysctl -n machdep.cpu.brand_string 2>/dev/null), $(( $(sysctl -n hw.memsize 2>/dev/null) / 1073741824 )) GB"
    echo "options: -programs target,baseline $*"
  } > results/ratios/$ex.txt
  for r in 95 75 50 25 5; do
    caffeinate -i ./_build/default/bench/bench.exe -example $ex -mix $r -programs target,baseline "$@" \
      > results/ratios/${ex}_$r.csv
  done
done

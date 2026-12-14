#!/bin/sh
# Times the target and the baseline of every example at a 50% read share on 32 evenly spaced table sizes, over
# the range where its trend shows, into results/linear/, with the commit, compiler and machine in
# results/linear/<example>.txt. Usage, from backend/: sh bench/run_linear.sh [bench options]
set -e
mkdir -p results/linear
dune build --profile release ./bench/bench.exe
while read ex step; do
  {
    echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "commit: $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- . ':!results' || echo ' (modified)')"
    echo "ocaml: $(ocamlopt -version)"
    echo "machine: $(sysctl -n hw.model 2>/dev/null) $(sysctl -n machdep.cpu.brand_string 2>/dev/null), $(( $(sysctl -n hw.memsize 2>/dev/null) / 1073741824 )) GB"
    echo "options: -mix 50 -programs target,baseline -n0 $step -nmax $((32 * step)) -step $step -budget 30 $*"
  } > results/linear/$ex.txt
  caffeinate -i ./_build/default/bench/bench.exe -example $ex -mix 50 -programs target,baseline \
    -n0 $step -nmax $((32 * step)) -step $step -budget 30 "$@" > results/linear/$ex.csv
done <<END
informer_cache 64000
entity_registry 64000
area_registry 64000
marker_grid 64000
delaying_queue 64000
provider_registry 1000
in_flight_requests 16000
user_search 2000
fuzzy_search 4000
window_store 16000
END

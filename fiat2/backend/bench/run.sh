#!/bin/sh
# Times an example on both mixes into results/, with the commit, compiler and machine in results/<example>.txt.
# Usage, from backend/: sh bench/run.sh <example> [bench options]
set -e
mkdir -p results
ex=$1; shift
dune build --profile release ./bench/bench.exe
{
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "commit: $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- . ':!results' || echo ' (modified)')"
  echo "ocaml: $(ocamlopt -version)"
  echo "machine: $(sysctl -n hw.model 2>/dev/null) $(sysctl -n machdep.cpu.brand_string 2>/dev/null), $(( $(sysctl -n hw.memsize 2>/dev/null) / 1073741824 )) GB"
  echo "options: $*"
} > results/$ex.txt
for mix in read write; do
  caffeinate -i ./_build/default/bench/bench.exe -example $ex -mix $mix "$@" > results/${ex}_$mix.csv
done

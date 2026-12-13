#!/bin/sh
# Times every example at a 50% read share into results/, one after another, as bench/run.sh does.
# Usage, from backend/: sh bench/run_all.sh [bench options]
for ex in provider_registry area_registry informer_cache entity_registry marker_grid window_store delaying_queue \
  in_flight_requests fuzzy_search user_search; do
  sh bench/run.sh $ex "$@"
done

#!/usr/bin/env bash
set -euo pipefail

repo_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
isabelle_bin=${ISABELLE:-isabelle}
example=all

usage() {
  printf 'Usage: %s [--example gf5|prime192|all]\n' "$0"
  printf '\nRun both examples by default. Set ISABELLE to the Isabelle executable if needed.\n'
}
while (($#)); do
  case "$1" in
    --example)
      if (($# < 2)); then usage >&2; exit 2; fi
      example=$2
      shift 2
      ;;
    --help|-h) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done
case "$example" in gf5|prime192|all) ;; *) usage >&2; exit 2 ;; esac

mkdir -p "$repo_dir/Execution/build"
run_dir=$(mktemp -d "$repo_dir/Execution/build/runtime.XXXXXX")
build_dir="$run_dir/build"

report_exit() {
  local status=$?
  if ((status != 0)); then
    printf 'Execution checks failed (exit %s).\n' "$status" >&2
    printf 'Retained artifacts and logs: %s\n' "$run_dir" >&2
  else
    printf 'Generated SML, transcripts and logs: %s\n' "$run_dir"
  fi
}
trap report_exit EXIT

run_logged() {
  local log=$1 status
  shift
  if "$@" > "$log" 2>&1; then
    return 0
  else
    status=$?
    printf 'Failed command; log: %s\n' "$log" >&2
    cat "$log" >&2
    return "$status"
  fi
}

mkdir -p "$build_dir"
# The unchanged drivers load ../runtime_tests*.ML from their working directory.
cp -- "$repo_dir/Execution/runtime_tests.ML" "$run_dir/runtime_tests.ML"
cp -- "$repo_dir/Execution/runtime_tests192.ML" "$run_dir/runtime_tests192.ML"

printf 'Building Stark_Execution...\n'
run_logged "$run_dir/build.log" "$isabelle_bin" build -d "$repo_dir" Stark_Execution
printf 'Exporting generated SML from the session database...\n'
run_logged "$run_dir/export.log" "$isabelle_bin" export -n -d "$repo_dir" \
  -O "$build_dir" -p 2 \
  -x 'Stark_Execution.Stark_Execution_Square:code/stark_execution.ML' \
  -x 'Stark_Execution.Stark_Execution_Square_192:code/stark_execution192.ML' Stark_Execution

# Export may succeed with no matches; fresh, nonempty outputs are mandatory.
for module in stark_execution.ML stark_execution192.ML; do
  if [[ ! -s "$build_dir/$module" ]]; then
    printf 'Missing or empty session export: %s\n' "$build_dir/$module" >&2
    exit 1
  fi
done

run_logged "$run_dir/polyml-home.log" "$isabelle_bin" getenv -b POLYML_HOME
run_logged "$run_dir/polyml-platform.log" "$isabelle_bin" getenv -b ISABELLE_PLATFORM64
polyml_home=$(< "$run_dir/polyml-home.log")
polyml_platform=$(< "$run_dir/polyml-platform.log")
poly="$polyml_home/$polyml_platform/poly"
if [[ ! -x "$poly" ]]; then
  printf 'Isabelle bundled Poly/ML executable is unavailable: %s\n' "$poly" >&2
  exit 1
fi

if [[ "$example" == gf5 || "$example" == all ]]; then
  printf 'Running GF(5) standalone checks...\n'
  (cd -- "$build_dir" && run_logged "$run_dir/gf5-runtime.log" \
    "$poly" --error-exit --script "$repo_dir/Execution/run_gf5.ML")
  run_logged "$run_dir/gf5-comparison.log" python3 -B "$repo_dir/Execution/check_runtime.py" \
    "$build_dir/stark_execution.ML" "$run_dir/gf5-runtime.log"
  cat "$run_dir/gf5-comparison.log"
fi
if [[ "$example" == prime192 || "$example" == all ]]; then
  printf 'Running prime192 standalone checks...\n'
  (cd -- "$build_dir" && run_logged "$run_dir/prime192-runtime.log" \
    "$poly" --error-exit --script "$repo_dir/Execution/run_prime192.ML")
  run_logged "$run_dir/prime192-comparison.log" python3 -B "$repo_dir/Execution/check_runtime192.py" \
    "$build_dir/stark_execution192.ML" "$run_dir/prime192-runtime.log"
  cat "$run_dir/prime192-comparison.log"
fi

#!/usr/bin/env bash
# Adapted from https://github.com/takkyu2/holsm-counting-lean (Apache-2.0).
# Run from the dedicated Linux checkout after the pinned dependency restore.
# One pass. Lake owns the full build DAG. No second serial build for timing.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/environment.sh
JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-4]$ ]] || { echo "VERIFY_JOBS must be 1..4" >&2; exit 2; }
start=$SECONDS
export TMPDIR="$PWD/.lake"
run=$(mktemp -d "$PWD/.lake/verify.XXXXXXXX")
echo "Local verification $(date -u +%FT%TZ) workspace=$run"
echo "JOBS=$JOBS LEAN_NUM_THREADS=$LEAN_NUM_THREADS LEAN_IMPORT_WORKERS=$LEAN_IMPORT_WORKERS OMP_NUM_THREADS=$OMP_NUM_THREADS OPENBLAS_NUM_THREADS=$OPENBLAS_NUM_THREADS MKL_NUM_THREADS=$MKL_NUM_THREADS PYTHONHASHSEED=$PYTHONHASHSEED"
/opt/palomar/bin/bwrap --version
sha256sum /opt/palomar/bin/bwrap
prefix=$(lean --print-prefix)
sha256sum "$prefix"/bin/{lean,lake,leanexport,leanchecker} "$prefix/src/lean/lake/Lake/CLI/Check.lean"
printf 'PalomarSubmission revision '
git -C "$PALOMAR" --no-optional-locks rev-parse HEAD
if [[ -d .lake/build/lib/lean/DirtyBH ]]; then
  echo "Using existing project build products"
else
  echo "Fresh project build, dependency cache restored"
fi

# Independent work alongside the single-threaded Lake scheduler. Keep
# diagnostics separate, and emit them in a fixed order even on failure.
pids=()
failed=0
finish_one() {
  if ! wait "${pids[0]}"; then failed=1; fi
  pids=("${pids[@]:1}")
}
launch() {
  if (( ${#pids[@]} >= JOBS )); then finish_one; fi
  local name=$1
  shift
  python3 -Bu scripts/measure.py "$name" "$@" >"$run/$name.log" 2>&1 &
  pids+=("$!")
}
launch build lake build Solution Challenge
launch sources python3 -Bu scripts/audit.py sources
launch dependencies python3 -Bu scripts/audit.py dependencies
while (( ${#pids[@]} )); do finish_one; done
cat "$run/sources.log" "$run/dependencies.log"
if ((failed)) || grep -E '^(error|warning):|^.* (error|warning): ' "$run/build.log"; then
  tail -80 "$run/build.log"
  exit 1
fi
tail -6 "$run/build.log"
python3 --version
uname -sm
sha256sum Challenge.lean Solution.lean comparator.json
sha256sum "$run/build.log"

python3 -Bu scripts/measure.py axioms bash -c \
  'lake env lean -j1 -DautoImplicit=false Axioms.lean > "$1"' _ "$run/axioms.log" || {
    cat "$run/axioms.log"
    exit 1
  }
cat "$run/axioms.log"
python3 -Bu scripts/audit.py axioms "$run/axioms.log"
python3 -Bu scripts/measure.py comparator bash scripts/compare.sh 2>&1 | tee "$run/comparator.log"
for result in "con-ron kernel accepts the solution" "Lean default kernel accepts the solution" \
              "Your solution is okay!"; do
  grep -Fxq "$result" "$run/comparator.log" || { echo "Missing $result" >&2; exit 1; }
done
python3 -B - "$run/comparator.log" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
hashes = re.findall(r"^Solution export (con-ron|leanchecker) sha256=([a-f0-9]{64})$", log, re.M)
if [name for name, digest in hashes] != ["con-ron", "leanchecker"] or hashes[0][1] != hashes[1][1]:
    raise SystemExit(f"Expected two matching export digests, got {hashes}")
if len(re.findall(r"^Exporting .* from Solution$", log, re.M)) != 1:
    raise SystemExit("Expected exactly one solution export")
print("Both kernels received the same solution export", hashes[0][1])
PY
echo "Local verification passed $(date -u +%FT%TZ) total_seconds=$((SECONDS-start))"

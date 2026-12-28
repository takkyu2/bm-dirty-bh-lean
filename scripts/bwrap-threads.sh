#!/bin/bash
# Lean 4.36's lake comparator uses --clearenv for every sandboxed child.
# Keep every sandbox flag, mount and original command verbatim. Only add
# the deterministic thread/seed environment to the child's bwrap arguments.
set -euo pipefail
flags=()
while (( $# )) && [[ $1 != -- ]]; do
  flags+=("$1")
  shift
done
[[ $# -ge 2 && $1 == -- ]] || exit 64
# Record the input before each kernel starts. Lake supplies one read-only
# temporary file as the final argument to both commands in Lean 4.36.
case "${2##*/}" in
  con-ron|leanchecker)
    [[ $# == 5 && -f "$5" && ! -L "$5" ]]
    sum=$(/usr/bin/sha256sum -- "$5")
    printf 'Solution export %s sha256=%s\n' "${2##*/}" "${sum%% *}" >&2
    ;;
esac
exec /opt/palomar/bin/bwrap "${flags[@]}" \
  --setenv LEAN_NUM_THREADS 1 --setenv LEAN_IMPORT_WORKERS 1 \
  --setenv OMP_NUM_THREADS 1 --setenv OPENBLAS_NUM_THREADS 1 \
  --setenv MKL_NUM_THREADS 1 --setenv PYTHONHASHSEED 0 "$@"

#!/usr/bin/env bash
# Reproduce the whole check with just a pinned cache of public dependencies.
# The new checkout and large logs stay on this Linux host, under .lake/.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/environment.sh
start=$SECONDS
echo "Standalone preparation $(date -u +%FT%TZ)"
df -Pk .
free -m
tree=$(mktemp -d "$PWD/.lake/standalone.XXXXXXXX")
echo "Standalone project $tree"
mkdir "$tree/.lake"
before="$tree/.lake/checkout.before"
after="$tree/.lake/checkout.after"
manifest() {
  find . \( -name .lake -o -name .git \) -prune -o -type f -print0 |
    LC_ALL=C sort -z | xargs -0 sha256sum
}
manifest > "$before"
tar --exclude=.lake --exclude=.git -cf - . | tar -C "$tree" -xf -
cp -a --reflink=auto .lake/packages "$tree/.lake/"
cd "$tree"
[[ ! -e .lake/build && ! -e .lake/config && ! -e .git ]]
sha256sum --check --quiet "$before"
# Verify that no project products or back-references entered via the cache.
python3 -B - <<'PY'
from pathlib import Path

packages = Path(".lake/packages").resolve()
for path in packages.rglob("*"):
    if path.is_symlink() and not path.resolve(strict=True).is_relative_to(packages):
        raise SystemExit(f"Dependency link outside the cache: {path}")
    if path.name == ".git" and not path.is_dir():
        raise SystemExit(f"Nonlocal repository: {path}")
    if path.name == "alternates" and path.parent.name == "info":
        raise SystemExit(f"External Git object cache: {path}")
    if path.parent.name == "lean" and path.name in {
        "DirtyBH", "Solution.olean", "Challenge.olean", "Axioms.olean"
    }:
        raise SystemExit(f"Project files in dependencies: {path}")
print("Dependency snapshot checked, no project artifacts")
PY
echo "Prepared in $((SECONDS-start)) seconds"
python3 -Bu scripts/measure.py verification bash scripts/verify.sh
manifest > "$after"
cmp "$before" "$after"
sha256sum "$after"
echo "Standalone verification passed $(date -u +%FT%TZ) including_preparation_seconds=$((SECONDS-start))"

#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
cache=(lake exe cache get Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Card Mathlib.Data.Finset.Card Mathlib.Data.Nat.Find)
case "${1:-build}" in
  setup) cmd=(bash -c 'MATHLIB_NO_CACHE_ON_UPDATE=1 lake update && "$@"' bash "${cache[@]}") ;;
  build) cmd=(lake build) ;;
  check) cmd=(lake env lean ProductNatarajan.lean) ;;
  bootstrap-check) cmd=(bash -c '"$@" && lake env lean ProductNatarajan.lean' bash "${cache[@]}") ;;
  *) printf '%s\n' 'usage: build.sh [setup|build|check]' >&2; exit 2 ;;
esac
exec python3 -c '
import fcntl, subprocess, sys
with open("/tmp/math-sprint-lean-build.lock", "a") as fd:
    fcntl.flock(fd, fcntl.LOCK_EX)
    raise SystemExit(subprocess.call(sys.argv[1:]))
' "${cmd[@]}"

#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
printf '$ python3 verification/check.py\n'
python3 verification/check.py
printf 'exit status: 0\n'

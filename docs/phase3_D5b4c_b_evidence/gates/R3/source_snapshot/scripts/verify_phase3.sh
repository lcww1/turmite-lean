#!/bin/sh
# D5b.4c-b audit: fresh outputs only; historical verifier wrappers are never called.
set -eu
TASK_ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec python3 "$TASK_ROOT/scripts/phase3/verify_D5b4c.py" "$@"

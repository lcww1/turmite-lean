#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# Historical evidence is read only; all fresh audits are recorded under D4b.
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_phase2_D4b.py --archive-sources "$@"

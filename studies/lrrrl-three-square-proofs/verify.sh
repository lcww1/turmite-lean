#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh Lean/verify.sh
sh Trio/verify.sh

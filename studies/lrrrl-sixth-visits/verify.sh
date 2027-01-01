#!/bin/sh
set -eu
cd "$(dirname "$0")"
for d in Seven Six Sixth GeneralSixth;do
    (cd "$d" && shasum -a 256 -c SHA256SUMS && sh verify.sh)
done

#!/bin/bash
set -euo pipefail
date -u
python3 -B src/twentyfourcheck.py
python3 -B src/heights.py --twentyfour
python3 -B src/bands.py --twentyfour
x=evidence/twentyfour
python3 -B src/adjacent.py "$x" "$x" --write
python3 -B src/last.py "$x" "$x" --write
python3 -B src/opening.py "$x" --write
python3 -B src/change.py original/study
date -u

#!/bin/bash
set -euo pipefail
public="$(cd "$1" && pwd)"
cd "$(dirname "$0")/.."
base="$public/studies/home-trips"
test "$(git -C "$public" rev-parse HEAD)" = "0e7e54be7e522eab6f4281a2ee1067f14f071d10"
python3 -B src/six.py
python3 -B src/view.py
python3 -B src/golly.py
python3 -B src/golly.py --layer
python3 -B src/golly.py --west
python3 -B src/approach.py
python3 -B src/direct.py
python3 -B src/twelvecheck.py "$base"
python3 -B src/heights.py --twelve
python3 -B src/bands.py --twelve
python3 -B src/adjacent.py evidence/twelve evidence/twelve
python3 -B src/last.py evidence/twelve evidence/twelve
python3 -B src/change.py "$base"
python3 -B src/record.py "$public"
python3 -B src/survival.py "$public"
python3 -B src/check26.py "$base"
python3 -B src/audit.py src/axioms.txt src/TripAuditNew.lean
python3 -B src/audit.py advanced/src/axioms.txt advanced/src/FurtherAudit.lean
python3 -B src/audit.py west/src/axioms.txt west/src/WestAudit.lean
python3 -B src/audit.py horizon/src/axioms.txt horizon/src/HorizonAudit.lean
python3 -B - "$base" <<'PY'
from pathlib import Path
import hashlib,sys
p=Path('evidence')
for r in (p/'freeze.txt').read_text().splitlines():
 if '  original/study/' in r:
    digest,name=r.split('  original/study/')
    assert hashlib.sha256((Path(sys.argv[1])/name).read_bytes()).hexdigest()==digest
def log(path):
 lines=path.read_text().splitlines()
 assert len(lines)==2794 and all(' matched ' in t for t in lines)
 return [r.split(' matched ')[0] for r in lines]
assert log(p/'metal.txt')==log(p/'lrrll/replay.txt')
print('Pinned initial hashes and both stage transcripts agree.')
PY

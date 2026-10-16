import sys
sys.dont_write_bytecode=True
from pathlib import Path
import hashlib
root=Path.cwd()
relative=Path(".lake/phase3_release/20261015T224211Z/committed_snapshot/.lake/closure_audit/verification_summary.json")
print("Checking required unchanged M2 main-41 execution-plan input:",relative,flush=True)
data=(root/relative).read_bytes()
assert hashlib.sha256(data).hexdigest()=="d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b"
print("COLD_PREREQUISITE_PASS")

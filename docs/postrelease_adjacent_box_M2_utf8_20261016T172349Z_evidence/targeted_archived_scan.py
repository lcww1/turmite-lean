import sys
sys.dont_write_bytecode=True
from pathlib import Path
import importlib.util
root=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location("unaltered_archived_scanner",root/"scripts/verify_phase2.py")
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
v.scan([Path(sys.argv[1]).resolve()])
print("ARCHIVED_SCAN_ACCEPT")

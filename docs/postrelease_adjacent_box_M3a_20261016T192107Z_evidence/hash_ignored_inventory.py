import sys
sys.dont_write_bytecode=True
from pathlib import Path
import hashlib,json,os
out=Path(__file__).resolve().parent
root=out.parents[1]
pre=json.loads((out/"preflight.json").read_text())
result={}
for n in pre["ignored_paths"]:
 p=root/n
 if p.is_symlink():result[n]={"kind":"symlink","target":os.readlink(p),"sha256_link_text":hashlib.sha256(os.fsencode(os.readlink(p))).hexdigest()}
 else:
  h=hashlib.sha256()
  with p.open("rb") as f:
   for data in iter(lambda:f.read(1048576),b""):h.update(data)
  result[n]={"kind":"file","size":p.stat().st_size,"sha256":h.hexdigest()}
path=out/"starting_ignored_inventory.json"
assert not path.exists()
path.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps({"ignored_paths_hashed":len(result),"bytes":sum(v.get("size",0) for v in result.values()),"inventory_sha256":hashlib.sha256(path.read_bytes()).hexdigest()}))

"""Pad the 96-square board and layer statistics with zeros. This changes no coordinates."""
import sys,struct
from pathlib import Path
z=Path(sys.argv[1]).read_bytes()
assert len(z)==11168 and struct.unpack_from('<qii',z)==(2**38,45,2)
out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
a=bytearray(128*128)
for y in range(96):
    j=128*(y+16)+16
    a[j:j+96]=z[32+96*y:32+96*(y+1)]
seed=z[16:32]+a
(out/'start.bin').write_bytes(seed)
(out/'before.bin').write_bytes(z[:16]+seed+z[9248:]+bytes(16*40))

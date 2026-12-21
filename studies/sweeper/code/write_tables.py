"""Emit the 3868 affine link intervals and the eight kernel checks."""
import sys
from pathlib import Path
from envelope import links,target

def line(a):return f'⟨{a.s},{a.c}⟩'
def arc(l,r):return f'⟨{line(l)},{line(r)}⟩'
with Path(sys.argv[1]).open('w') as f:
    emit=lambda s: print(s,file=f)
    emit('''import Affine
namespace Sweeper.Memory.Affine
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
''')
    for q in range(3):
        blocks=[]
        data=[arc(l,r) for _,l,r,_,_ in links(q)]
        for k in range(0,len(data),32):
            name=f'bank{q}_{k//32}'
            emit(f'def {name} : List Arc := [\n  '+',\n  '.join(data[k:k+32])+']')
            blocks.append(name)
        emit(f'def caps{q} : Table := [\n  '+',\n  '.join(blocks)+']')
        for i,(l,r,g) in enumerate(target(q)):
            emit(f'''
theorem seg{q}_{i} : verifies caps{q} {arc(l,r)} {line(g)} := by decide +kernel''')
    emit('end Sweeper.Memory.Affine')

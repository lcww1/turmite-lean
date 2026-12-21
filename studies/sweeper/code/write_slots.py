"""Export every slot, including repetitions, as small Lean definitions."""
import sys
from pathlib import Path
from shape import cert
names={'T':'top','B':'bottom','M':'mid'}
with Path(sys.argv[1]).open('w') as f:
    emit=lambda s: print(s,file=f)
    emit('''import Shapes
namespace Sweeper.Memory.Shape
open Band
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
''')
    for q in range(3):
        blocks=[]
        data=[f'⟨{names[k[0]]},{v[0]},{v[1]},{v[2]}⟩' for k,v in cert(q+60).items()]
        for k in range(0,len(data),32):
            name=f'bank{q}_{k//32}'
            emit(f'def {name} : List Slot := [\n  '+',\n  '.join(data[k:k+32])+']')
            blocks.append(name)
        emit(f'def table{q} : Table := [\n  '+',\n  '.join(blocks)+']')
        values=['158,271,31,66','143,266,31,63','150,251,30,62'][q]
        emit(f'def lim{q} : Limits := ⟨{values}⟩')
        emit(f'theorem checked{q} : cert table{q} lim{q} := by decide +kernel')
    emit('end Sweeper.Memory.Shape')

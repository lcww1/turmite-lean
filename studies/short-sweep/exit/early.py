"""Read the independent entrance projection and verify the selected phase statements."""
from pathlib import Path
import json,sys
from extract import P,WORD,V,RX,RY
from generate import SIDES

ROOT=Path(__file__).resolve().parent

def generate():
    record=json.loads((ROOT/'entrance.json').read_text())
    T=record['clock']
    assert T==3623949267461 and record['departed']==623385418
    x,y,h=record['head']
    assert (x,y,h)==(1705,-13734,1)
    field={(x,y):c for x,y,c in record['cells']}
    assert len(field)==132 and all(1<=v<=8 for v in field.values())
    assert field.pop((1705,-13734))==7 and field.pop((1705,-13735))==3
    x,y,h=1706,-13735,1
    l,r,b,u=1706,1728,-13747,-13727
    def slot(x,y):
        assert l<=x<=r and b<=y<=u
        return x-l+(y-b)*(r-l+1)
    milestones={
        3623952824064: (19720,-31748,2,0,623826625),
        4000000000000: (1904056062,-1904068082,0,1,47272716825),
        8000000000000: (22157220616,-22157232638,0,2,543475248449)
    }
    checkpoints=sorted(set(range(0,1581,79))|{1578,1579}|
                       {(t-T-2)%P for t in milestones})
    code=sum(v<<(8*slot(*z))for z,v in field.items())
    found=0
    phases={}
    states={}
    points=set()
    for i in range(P+1):
        digit=(code>>(8*slot(x,y)))&255
        if i in checkpoints:
            phases[i]=x,y,h,digit%8,found+(digit==0)
            states[i]=f'⟨({x},{y}),.{SIDES[h]},{hex(code)},{found}⟩'
        if i==P:break
        points.add((x,y))
        code+=1<<(8*slot(x,y))
        found+=digit==0
        h=(h+(1 if WORD[digit%8]=='R' else -1))%4
        x+=V[h][0];y+=V[h][1]
    assert (x,y,h,found)==(1714,-13743,1,196)
    assert len(points)==326 and set(field)<=points
    mask=set()
    for x,y in points:
        while x<=r and y>=b:
            mask.add((x,y))
            x+=RX;y+=RY
    assert len(mask)==337
    flags=sum(1<<slot(*z) for z in mask)
    lines=[]
    put=lines.append
    put(f'''import Frames

/-!
# First complete translating cycle and exact sample times

This second witness comes from the smaller independent entrance projection.
The first two exceptional cells are outside this panel.
-/
namespace TurmiteLean.Highways.Reserve.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def anchor : Nat := {T}
def start := anchor+2
def field : Zone := ⟨⟨{l},{b},{r-l+1},{u-b+1}⟩,{hex(flags)}⟩
''')
    for i,s in states.items():put(f'def pc{i} : Packed := {s}')
    put('')
    for i,j in zip(checkpoints,checkpoints[1:]):
        put(f'theorem seg{i} : field.Leg pc{i} pc{j} {j-i} := Zone.leg (by decide +kernel)')
    def joined(a,b):
        items=[f'seg{i}'for i in checkpoints if a<=i<b]
        def join(items):
            if len(items)==1:return items[0]
            j=len(items)//2
            return '(Zone.Leg.append '+join(items[:j])+' '+join(items[j:])+')'
        return join(items)
    put(f'''
def model := field.expand pc0

theorem first : field.Leg pc0 pc790 790 := {joined(0,790)}
theorem last : field.Leg pc790 pc1580 790 := {joined(790,1580)}
theorem reset : field.checked pc0 pc1580=true := by decide +kernel

theorem lap : Lap field.Scope model :=
  Zone.lap first last reset (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem initial : model.head.observe=⟨(1706,-13735),.east,1⟩ := by decide +kernel
''')
    for i in (1578,1579):
        x,y,h,c,g=phases[i]
        put(f'''theorem before{i} {{T : Nat}} (hit : Agree field.Scope model (orbit word T)) :
    (orbit word (T+{i})).observe=⟨({x},{y}),.{SIDES[h]},{c}⟩ :=
  Zone.reading_at lap hit {joined(0,i)} 0 (by decide)
    (by omega) (by decide +kernel)
''')
    for t,row in milestones.items():
        k,i=divmod(t-T-2,P)
        x,y,h,c,g=phases[i]
        x+=RX*k;y+=RY*k
        num=record['departed']+k*196+g
        assert (x,y,h,c,num)==row
        put(f'''theorem segment{i} : field.Leg pc0 pc{i} {i} := {joined(0,i)}

theorem head{t} (hit : Agree field.Scope model (orbit word start)) :
    (orbit word {t}).observe=⟨({x},{y}),.{SIDES[h]},{c}⟩ :=
  Zone.reading_at lap hit segment{i} {k} (by decide)
    (by decide +kernel) (by decide +kernel)

theorem area{t} (hit : Aligned field.Scope model (run launch start) 0)
    (prior : fresh launch start=623385418) :
    HasSize (Territory {t}) {num} :=
  Zone.size_at lap hit segment{i} {k} (by decide)
    (by decide +kernel) prior (by decide +kernel)
''')
    put('end TurmiteLean.Highways.Reserve.Early')
    for name in ['lap','before1578','before1579']+[f'{s}{t}' for t in milestones for s in ['head','area']]:
        put(f'#print axioms TurmiteLean.Highways.Reserve.Early.{name}')
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    target=ROOT/'Early.lean'
    result=generate()
    if '--check' in sys.argv: assert result==target.read_text()
    else: target.write_text(result)

"""Produce finite packed states, leg checks and an explicit 337-cell mask."""
import csv,sys
from pathlib import Path
from extract import WORD,X,Y,D,T,P,RX,RY,V,lap

ROOT=Path(__file__).resolve().parent
SIDES=('north','east','south','west')

def generate():
    with (ROOT/'zone.csv').open() as f:
        lines=csv.reader(f)
        assert next(lines)==['x','y','departure','stored']
        rows=[tuple(map(int,row)) for row in lines]
    mask={(x,y)for x,y,_,_ in rows}
    patch={(x,y):v for x,y,_,v in rows}
    assert len(mask)==len(rows)==337 and all(0<=v<=8 for v in patch.values())
    trace,values=lap(patch)
    touched={q[:2] for q in trace}
    assert len(touched)==323 and touched=={(x,y)for x,y,hit,_ in rows if hit}
    l,r,b,u=(19717,19736,-31756,-31735)
    def slot(x,y):
        assert l<=x<=r and b<=y<=u
        return x-l+(y-b)*(r-l+1)
    hull=set()
    for x,y in touched:
        while x<=r and y>=b:
            hull.add((x,y))
            x+=RX;y+=RY
    assert mask==hull
    flags=sum(1<<slot(*z) for z in mask)
    code=sum(v<<(8*slot(*z))for z,v in patch.items())
    assert sum(v%8!=0 for v in patch.values())==117 and sum(v!=0 for v in patch.values())==127
    xs=trace+[(X+RX,Y+RY,D,values[X+RX,Y+RY])]
    check={}
    count=0
    for i,(x,y,h,old) in enumerate(xs):
        v=slot(x,y)
        raw=(code>>(8*v))&255
        assert old==raw%8
        if i%79==0:
            check[i]=f'⟨({x},{y}),.{SIDES[h]},{hex(code)},{count}⟩'
        count+=raw==0
        code+=1<<(8*v)
    out=[]
    put=out.append
    put(f'''import Reset

/-!
# Literal {WORD}, departure footprint and forward read zone

Only the finite launch and one period are computed here.
-/
namespace TurmiteLean.Highways.Reserve

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def band : Zone := ⟨⟨{l},{b},{r-l+1},{u-b+1}⟩,{hex(flags)}⟩
def epoch : Nat := {T}
''')
    for i,p in check.items():put(f'def at{i} : Packed := {p}')
    put('')
    for i in range(0,P,79):
        put(f'theorem leg{i} : band.Leg at{i} at{i+79} 79 := Zone.leg (by decide +kernel)')
    def join(items):
        if len(items)==1:return items[0]
        j=len(items)//2
        return '(Zone.Leg.append '+join(items[:j])+' '+join(items[j:])+')'
    put(f'''
def reference := band.expand at0
def seed := reference.head

theorem first_half : band.Leg at0 at790 790 :=
  {join([f'leg{i}' for i in range(0,790,79)])}

theorem second_half : band.Leg at790 at1580 790 :=
  {join([f'leg{i}' for i in range(790,1580,79)])}

theorem closure : band.checked at0 at1580=true := by decide +kernel

theorem verified : Lap band.Scope reference :=
  Zone.lap first_half second_half closure (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem pose : seed.cell=({X},{Y}) ∧ seed.heading=.south := by decide +kernel

theorem initial_read : seed.read=0 ∧ reference.prior seed.cell=false := by decide +kernel

theorem bounded (z : Cell) (h : seed.symbols z≠0) :
    {l}≤z.1 ∧ z.1≤{r} ∧ {b}≤z.2 ∧ z.2≤{u} := by
  have inside : band.frame.Inside z := by
    apply Classical.byContradiction
    intro off
    exact h (by simp [seed,reference,Zone.expand,Zone.raw,off])
  simp only [Panel.Inside,band] at inside
  omega

theorem seeded : Highway (fun i => (execute seed i).observe) :=
  verified.continuation (s:=seed) ⟨rfl,rfl,fun _ _ => rfl⟩

end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.verified
#print axioms TurmiteLean.Highways.Reserve.seeded
#print axioms TurmiteLean.Highways.Reserve.bounded
''')
    return '\n'.join(out)

if __name__=='__main__':
    target=ROOT/'Literal.lean'
    proof=generate()
    if '--check' in sys.argv:assert target.read_text()==proof
    else:target.write_text(proof)

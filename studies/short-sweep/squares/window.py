"""Eight full windows give exact boxes before, during and after every strip."""
import sys
from sample import CASES, V, ROOT, sample, chain

def windows(name):
    n,T,d,*_=CASES[name]
    _,proved,blocks,trace=sample(name)
    word='LLLR'+'L'*(n-5)+'R'
    ref=[(t,e) for e,(a,num,_,_,v,_) in enumerate(blocks)if v for t in range(a,a+num)]
    bounds=[]
    times=[]
    edges=[]
    for j in range(8):
        lo=blocks[2*j+1][0]
        faces=[]
        for axis,g in [(0,-1),(0,1),(1,-1),(1,1)]:
            score,when,off,rig=max((g*trace[t][axis]-delta*2,-t,-delta,e)
                for t,e in ref for delta in ([0,1] if t<lo else [1]))
            faces.append((score*g,-when,-off,rig))
        bounds.append([q[0]for q in faces])
        times.append(faces[(3,1,2,0)[j%4]][1])
        edges.append(faces)
    times.append(d)
    lines=[]
    put=lines.append
    put(f'''import Window
import Samples{n}

/-!
# Every extent change for {word} from block 1

Window i lasts from the first point of face i until the first point
of the next face, excluding the latter. The order is N, E, S, W twice.
-/
namespace StripMotion.{name}
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def gate0 : Duration := fun _ _ => 0
def point0 := s0
def point8 := s17
theorem zero_gate : band.segment (.fixed NW) point0 point0 0=true := by decide +kernel
theorem start_gate :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame point0) gate0 := band.checked fits zero_gate
''')
    for j in range(1,8):
        x,y,h,k=trace[times[j]][:4]
        dx,dy=V[h]
        put(f'def point{j} : Packed := ⟨⟨({x},{y}),({dx},{dy})⟩,{hex(k)}⟩')
    for j,(a,z,box,faces) in enumerate(zip(times,times[1:],bounds,edges)):
        idx=2*j+1
        v=blocks[idx-1][4]
        vnext=blocks[idx+1][4]
        sec=blocks[idx][3]
        l,r,b,u=box
        lo=blocks[idx][0]
        assert lo>a and lo+32<z
        param='a' if j%2==0 else 'b'
        coef=f'({param}+1)*32'
        put(f'''
def rect{j} : Box := ⟨{l},{r},{b},{u}⟩
def mask{j} := band.tight rect{j}
theorem okay{j} : ∀ i,i≤mask{j}.high → actual.cyclic i=mask{j}.v i := fits

def gate{j+1} : Duration := fun a b => gate{j} a b + {lo-a} + {coef} + {z-lo-32}
theorem gate{j+1}_time (i : Nat) : gate{j+1} i i={z}+{32*(j+1)}*i := by
  unfold gate{j+1}
  {'rw [gate'+str(j)+'_time]' if j else 'unfold gate0'}
  omega

theorem depart{j} : mask{j}.segment (.fixed {v}) point{j} s{idx} {lo-a}=true := by decide +kernel
theorem strip{j} : mask{j}.segment ({sec}) s{idx} s{idx+1} 32=true := by decide +kernel
theorem arrive{j} : mask{j}.segment (.fixed {vnext}) s{idx+1} point{j+1} {z-lo-32}=true := by decide +kernel''')
        if j:
            put(f'''theorem nest{j} : ∀ z,mask{j-1}.P z → mask{j}.P z :=
  band.nest (r:=rect{j-1}) (s:=rect{j}) (by
    intro z hz
    simp only [Box.Inside,rect{j-1},rect{j}] at hz ⊢
    omega)''')
            first=f'(Checked.weaken nest{j} cover{j-1})'
        else:first='(mask0.checked okay0 (q:=.fixed NW) (s:=point0) (t:=point0) (n:=0) (by decide +kernel))'
        terms=[first]+[f'(mask{j}.checked okay{j} {kind}{j})' for kind in ('depart','strip','arrive')]
        put(f'''theorem cover{j} :
    Checked layout mask{j}.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      {vnext} (Packed.inflate frame point{j+1}) gate{j+1} := by
  have check := {chain(terms,'Checked.seq')}
  exact check

theorem reached{j+1} :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      {vnext} (Packed.inflate frame point{j+1}) gate{j+1} :=
  Checked.weaken (band.loosen (r:=rect{j})) cover{j}
''')
    for j,(a,z,box,faces) in enumerate(zip(times,times[1:],bounds,edges)):
        put(f'''theorem window{j} (k t : Nat)
    (lo : {T}+(Certificate.ticks {d} (k+1)+({a}+{32*j}*(k+1)))≤t)
    (hi : t<{T}+(Certificate.ticks {d} (k+1)+({z}+{32*(j+1)}*(k+1)))) :
    Extent (pathOf actual) t (rect{j}.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask{j}.P z → (witness fits).P z ∧ rect{j}.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤{d}) duration sub
    cover{j} (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect{j},span]
    omega
  · rw [gate{j+1}_time]
    exact hi''')
        for axis,(value,at,delta,rig) in enumerate(faces):
            p=rig//2
            assert times[p]==at
            vertex=blocks[rig][4]
            current='k' if delta else '(k+1)'
            coord='fst' if axis<2 else 'snd'
            proof='start_gate' if p==0 else f'reached{p}'
            rule='unfold gate0' if p==0 else f'rw [gate{p}_time]'
            simp=('NW,' if vertex=='NW' else 'SE,' if vertex=='SE' else '')
            x,y,h=trace[at][:3]
            dx,dy=V[h]
            put(f'''  · refine (witness fits).touches arrived (by decide : 128≤{d}) duration
      {proof} Prod.{coord} {current} ?_ ?_
    · {rule}''')
            if delta:put(f'      rw [Certificate.ticks_next (by decide : 128≤{d})] at lo')
            put(f'''      omega
    · change (Pose.shift ⟨({x},{y}),({dx},{dy})⟩
        (Corner.shift {vertex} layout {current} {current})).loc.{axis//2+1}=_
      simp [Pose.shift,{simp}Corner.shift,layout,signed,span,add,Box.widen,rect{j}] <;> omega''')
        put('')
    for row,j,i in proved:
        t=int(row['t'])
        x,y,h,c,area,w,ht,l,r,b,u=[int(row[k])for k in
            ('x','y','h','old','visited','width','height','west','east','south','north')]
        dx,dy=V[h]
        put(f'''theorem snapshot{t} :
    Sample actual {t} {area} ⟨({x},{y}),({dx},{dy})⟩ {c} ∧
    Extent (pathOf actual) {t} ⟨{l},{r},{b},{u}⟩ ∧
    Box.width ⟨{l},{r},{b},{u}⟩={w} ∧ Box.height ⟨{l},{r},{b},{u}⟩={ht} := by
  exact ⟨sample{t},window{i//2} {j-1} {t} (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩
''')
    put(f'end StripMotion.{name}')
    for row,j,i in proved:put(f'#print axioms StripMotion.{name}.snapshot{row["t"]}')
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    for name,(n,*_) in CASES.items():
        result=windows(name)
        target=ROOT/f'Windows{n}.lean'
        if '--check' in sys.argv:assert result==target.read_text()
        else:target.write_text(result)

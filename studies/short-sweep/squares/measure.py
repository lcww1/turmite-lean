"""Count distinct physical sites through the exact later joins, terminal included."""
import re, sys
from generate import CASES, V, ROOT, proof

def measure(name):
    n,T,d,box,_,m,offset,landing = CASES[name]
    l,r,b,u=box
    segments = re.findall(r'theorem seg\d+ : band.segment \((.*?)\) s\d+ s\d+ (\d+)=true',proof(name))
    assert len(segments)==17
    word='LLLR'+'L'*(n-5)+'R'
    x=y=h=k=0
    visits={}
    counts=[]
    for t in range(T+d+1):
        counts.append(len(visits))
        if t==T+m+1:
            dx,dy=V[h]
            packed=f'⟨⟨({x},{y}),({dx},{dy})⟩,{hex(k)}⟩'
        old=visits.get((x,y),0)
        visits[x,y]=old+1
        k+=1<<(8*((y-b)*(r-l+1)+x-l))
        h=(h+(1 if word[old%n]=='R' else -1))%4
        x+=V[h][0]; y+=V[h][1]
    lines=[]
    put=lines.append
    put(f'''import Counted
import {name}
/-!
# Exact distinct-site counts for {word}

A count through physical time t includes the location of the head at t.
The last segment therefore runs one departure beyond the join.
-/
namespace StripMotion.{name}
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def afterMark : Packed := {packed}
''')
    def balance(items):
        if len(items)==1:return items[0]
        n=len(items)//2
        return '(Measured.join '+balance(items[:n])+' '+balance(items[n:])+')'
    pre=[]
    for i,a in enumerate(range(0,T,128)):
        z=min(T,a+128)
        target='s0' if z==T else f'q{i+1}'
        pre.append(f'count{i}')
        put(f'''theorem count{i} : Measured frame actual q{i} {target} {z-a} {counts[z]-counts[a]} := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)
''')
    put(f'''theorem start_count : Measured frame actual q0 s0 {T} {counts[T]} := by
  exact {balance(pre)}
''')
    t=T
    costs=[]
    slope=0
    for i,(sec,size) in enumerate(segments):
        z=t+int(size)
        fixed=sec.startswith('.fixed')
        count=counts[z]-counts[t]
        if t<T+m<z:
            assert fixed
            marker=i
            extra=T+m+1-t
            corner=sec[7:]
            pslope=slope
            partialcosts=costs+[str(counts[T+m+1]-counts[t])]
            put(f'''theorem throughSeg : band.segment ({sec}) s{i} afterMark {extra}=true := by decide +kernel
theorem throughCost : Packed.bumpCount frame band.v {extra} s{i}={partialcosts[-1]} := by decide +kernel
''')
        costs.append(str(count) if fixed else f"({'a' if sec.startswith('.horizontal') else 'b'}+1)*{count}")
        if not fixed:slope+=count
        put(f'theorem cost{i} : Packed.bumpCount frame band.v {size} s{i}={count} := by decide +kernel')
        t=z
    assert t==T+d and slope==32
    put('')
    for label,start,stop,v0,v1,expr in [
            ('early',0,4,'NW','SE',costs[:4]),
            ('late',4,17,'SE','NW',costs[4:]),
            ('partialRun',0,marker,'NW',corner,partialcosts)]:
        terms=[f'(band.tally fits seg{i} cost{i})' for i in range(start,stop)]
        end=f's{stop}'
        time=label
        if label=='partialRun':
            terms.append('(band.tally fits throughSeg throughCost)')
            end='afterMark'
            time='(fun a b => partialRun a b+1)'
        join=terms[0]
        for term in terms[1:]:join=f'(Tallied.join {join} {term})'
        put(f'''def {label}Gain : Duration := fun a b => {' + '.join(expr)}
theorem {label}_cost :
    Tallied layout band.P (raw actual.cyclic) {v0} (Packed.inflate frame s{start})
      {v1} (Packed.inflate frame {end}) {time} {label}Gain := by
  have result := {join}
  exact result
''')
    g=counts[T+d]-counts[T]-16
    part=counts[T+m+1]-counts[T]
    base=counts[T]+g*offset+16*offset**2+part+pslope*offset
    assert g+32*offset+pslope==2036
    assert base=={14:64772,15:64769}[n]
    put(f'''theorem gain_law (j : Nat) : earlyGain j j + lateGain j j={g}+16+32*j := by
  unfold earlyGain lateGain
  omega

theorem partial_gain (j : Nat) : partialRunGain j j={part}+{pslope}*j := by
  unfold partialRunGain
  omega

theorem prior (j : Nat) :
    fresh (raw actual.cyclic) blankWalk ({T}+Certificate.ticks {d} j) =
      {counts[T]}+{g}*j+16*j*j :=
  (witness fits).block_fresh arrived (by decide : 128≤{d}) duration
    (Measured.from_blank start_count) (Tallied.join early_cost late_cost) gain_law j

theorem later_area (k : Nat) :
    Area actual ({landing}+Certificate.ticks 16316 k)={base}+2036*k+16*k*k := by
  have eq : {landing}+Certificate.ticks 16316 k+1=
      {T}+(Certificate.ticks {d} (k+{offset})+(partialRun (k+{offset}) (k+{offset})+1)) := by
    rw [partial_time]
    unfold Certificate.ticks
    grind
  unfold Area
  rw [eq,(witness fits).part_fresh arrived (by decide : 128≤{d}) duration partialRun_cost,
      prior,partial_gain]
  grind

theorem physical_area (k : Nat) :
    HasSize (Territory actual ({landing}+Certificate.ticks 16316 k)) ({base}+2036*k+16*k*k) := by
  rw [←later_area]
  exact area_cardinality _ _

end StripMotion.{name}
#print axioms StripMotion.{name}.later_area
#print axioms StripMotion.{name}.physical_area
''')
    return '\n'.join(lines)

if __name__=='__main__':
    for name,(n,*_) in CASES.items():
        result=measure(name)
        target=ROOT/f'Measured{n}.lean'
        if '--check' in sys.argv:assert result==target.read_text()
        else:target.write_text(result)

"""Produce explicit checkpoint data and their Lean proofs by transparent reduction."""
from pathlib import Path
from dataclasses import dataclass
from itertools import groupby
import sys
import csv
ROOT=Path(__file__).resolve().parent
V=((0,1),(1,0),(0,-1),(-1,0))
CASES={
  'Short14': (14,3232,1308,(-13,12,-12,12),(1,-5,0,-2),775,58,512319),
  'Short15': (15,13302,1852,(-15,17,-17,17),(-2,0,-1,6),882,56,519304)
}

def proof(name):
    n,t0,duration,box,cuts,mark,later,landing=CASES[name]
    word='L'*3+'R'+'L'*(n-5)+'R'
    l,r,b,u=box
    across,below,east,west=cuts
    L,R,B,U=l+5,r-5,b+5,u-5
    def inside(x,y):return l<=x<=r and b<=y<=u
    def slot(x,y):return (y-b)*(r-l+1)+x-l
    def region(x,y):
        assert inside(x,y) and not (L<=x<=R and B<=y<=U)
        return (across if y>U else below,east if x>R else west)
    def role(x,y):
        c,d=region(x,y)
        if c<=x<c+4:return 0 if y>U else 1
        if d<=y<d+4:return 2 if x>R else 3
        return -1
    def images(x,y):
        c,d=region(x,y)
        for dx in ((-2,) if x<c else (2,) if x>=c+4 else (-2,2)):
            for dy in ((-2,) if y<d else (2,) if y>=d+4 else (-2,2)):
                yield x+dx,y+dy
    def pack(x,y,h,k):
        dx,dy=V[h]
        return f'⟨⟨({x},{y}),({dx},{dy})⟩,{hex(k)}⟩'
    x=y=h=k=0
    steps={}
    visited=set()
    log=[]
    pre=[]
    for t in range(t0+duration+1):
        assert inside(x,y)
        visited.add((x,y))
        prev=(k>>(8*slot(x,y)))&255
        if t<t0:
            if t%128==0:pre.append((t,pack(x,y,h,k)))
        else:
            if t==t0:
                initial=k
                area0=len(visited)
            log.append((x,y,h,k,prev,role(x,y)))
        if t==t0+duration:break
        assert prev<255
        k+=1<<(8*slot(x,y))
        h=(h+(1 if word[prev%n]=='R' else -1))%4
        x+=V[h][0]
        y+=V[h][1]
    points={e[:2]for e in log}
    queue=sorted(points)
    for x,y in queue:
        value=(initial>>(8*slot(x,y)))&255
        for a,c in images(x,y):
            if inside(a,c):
                assert ((k>>(8*slot(a,c)))&255)==value
                if (a,c) not in points:
                    queue.append((a,c));points.add((a,c))
            else:assert not value
    mask=sum(1<<slot(x,y) for x,y in points)
    pieces=[]
    for side,g in groupby(range(duration),lambda i:log[i][5]):
        at=list(g)
        pieces.append((at[0],at[-1]+1,side))
    assert len(pieces)==17 and all(t>=0 for t in (t0,duration))
    assert [e[2] for e in pieces if e[2]>=0]==[0,2,1,3]*2
    lines=[]
    put=lines.append
    put(f'''import Approach
/-!
# {word} from an entirely blank field

Independent kernel checks cover all prefix steps, all reference block
steps, every interface displacement and all needed forward images.
-/
namespace StripMotion.{name}
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def layout : Plan where
  step := 2
  pos := by decide
  left := {L}
  right := {R}
  low := {B}
  high := {U}
  across := fun y => if y>{U} then {across} else {below}
  along := fun x => if x>{R} then {east} else {west}
  across_inner := by intro y; split <;> decide
  along_inner := by intro x; split <;> decide
  north := by intros; split <;> (try split) <;> omega
  south := by intros; split <;> (try split) <;> omega
  east := by intros; split <;> (try split) <;> omega
  west := by intros; split <;> (try split) <;> omega

def frame : Panel := ⟨{l},{b},{r-l+1},{u-b+1}⟩

def band : Band where
  plan := layout
  frame := frame
  margin := 5
  positive := by decide
  mask := fun z => decide (({hex(mask)} / 2^frame.slot z)%2=1)
  v := fun i => decide (i=3)
  high := 8
  low := by decide

def Compatible (w : Word) := ∀ i,i≤band.high → w.cyclic i=band.v i

def actual : Word := ⟨{n}, by decide, fun j => decide (j=3 ∨ j={n-1})⟩

theorem fits : Compatible actual := by
  have ok : ∀ j : Fin 9, actual.cyclic j.val=band.v j.val := by decide +kernel
  intro i h
  exact ok ⟨i,Nat.lt_succ_of_le h⟩
''')
    for i,(a,s) in enumerate(pre):
        put(f'def q{i} : Packed := {s}')
    for i,(a,z,side) in enumerate(pieces+[(duration,duration,-1)]):
        put(f'def s{i} : Packed := {pack(*log[a][:4])}')
    put(f'def mark : Packed := {pack(*log[mark][:4])}\n')
    for i,(a,s) in enumerate(pre):
        target=f'q{i+1}' if i+1<len(pre) else 's0'
        delta=min(t0-a,128)
        put(f'''theorem pre{i} : begins frame actual q{i} {target} {delta} := by
  exact begins.checked (by decide +kernel)
''')
    def join(items,op):
        if len(items)==1:return items[0]
        m=len(items)//2
        return '('+op+' '+join(items[:m],op)+' '+join(items[m:],op)+')'
    put(f'''theorem blank_approach :
    BlankStart frame actual s0 {t0} := by
  exact begins.from_blank {join([f"pre{i}"for i in range(len(pre))],"begins.join")}
''')
    vertex="NW"
    durations=[]
    for i,(a,z,side) in enumerate(pieces):
        if side==-1:
            sec='.fixed '+vertex
            durations.append(str(z-a))
        else:
            sec=['.horizontal true true','.horizontal false false',
                 '.vertical true false','.vertical false true'][side]
            vertex=['⟨true,true⟩','⟨false,false⟩','SE','NW'][side]
            durations.append(f"({'a' if side<2 else 'b'}+1)*{z-a}")
        put(f'theorem seg{i} : band.segment ({sec}) s{i} s{i+1} {z-a}=true := by decide +kernel')
        if a<mark<z:
            assert side==-1
            put(f'theorem markSeg : band.segment ({sec}) s{i} mark {mark-a}=true := by decide +kernel')
            checkpoint=(i,vertex,mark-a)
    put('')
    refs=[]
    for i in range(0,u-b+1,4):
        j=min(i+4,u-b+1)
        put(f'theorem row{i} : band.rowTest s0 s17 {i} {j}=true := by decide +kernel')
        refs.append(f'(band.verifyRows s0 s17 {i} {j} row{i})')
    put(f'''theorem closed : band.closes s0 s17=true :=
  band.allRows s0 s17 {join(refs,'Band.Rows.append')}
''')
    mid,corner,delta=checkpoint
    for label,start,stop,v0,v1 in [('early',0,4,'NW','SE'),('late',4,17,'SE','NW'),('partialRun',0,mid,'NW',corner)]:
        terms=durations[start:stop]
        end=f's{stop}'
        items=[f'(band.checked h seg{i})' for i in range(start,stop)]
        if label=='partialRun':
            terms.append(str(delta))
            end='mark'
            items.append('(band.checked h markSeg)')
        d=' + '.join(terms)
        # Checked.seq adds durations in the same left-associative order.
        expr=items[0]
        for item in items[1:]:expr=f'(Checked.seq {expr} {item})'
        put(f'''def {label} : Duration := fun a b => {d}
theorem {label}_verified {{w : Word}} (h : Compatible w) :
    Checked layout band.P (raw w.cyclic) {v0} (Packed.inflate frame s{start})
      {v1} (Packed.inflate frame {end}) {label} := by
  exact {expr}
''')
    x0,y0,h0=log[0][:3]; xm,ym,hm=log[mark][:3]
    xd,yd=V[hm]
    sign=1 if xm>0 else -1
    moveX='+' if sign==1 else '-'
    extra=sum(q-a for a,q,s in pieces if q<=mark and s>=0)
    assert t0+later*(duration-128)+128*later**2+mark+extra*later==landing
    assert duration-128+2*128*later+extra==16316-128
    put(f'''def witness {{w : Word}} (h : Compatible w) : Certificate layout (raw w.cyclic) where
  P := band.P
  margin := band.margin
  nonnegative := band.positive
  outside := fun _ hz => (band.bounded hz).2.1
  inside := fun _ hz => (band.bounded hz).2.2
  blank := 0
  entrance := Packed.inflate frame s0
  exit := Packed.inflate frame s17
  corner := NW
  duration := fun a b => early a b + late a b
  positive := by decide
  checked := Checked.seq (early_verified h) (late_verified h)
  pose := by decide +kernel
  closure := fun _ hz _ e => (band.passed closed hz e).1
  compare := fun _ hz _ e => (band.passed closed hz e).2

def opposite {{w : Word}} (h : Compatible w) : (witness h).Opposite where
  northwest := rfl
  midway := Packed.inflate frame s4
  front := early
  back := late
  first := early_verified h
  second := late_verified h
  total := rfl

theorem duration (a b : Nat) : early a b + late a b={duration}+128*(a+b) := by
  unfold early late
  omega

theorem arrived : (witness fits).Arrived {t0} := by
  refine ⟨blank_approach.eq,?_⟩
  intro z out
  change layout.Exterior 5 z at out
  have outside : ¬frame.Inside z := by
    simp only [Plan.Exterior,layout] at out
    simp only [Panel.Inside,frame]
    omega
  change frame.decode s0.code z=0
  simp [Panel.decode,outside]

theorem escapes : Frontiers (pathOf actual) ∧ Escapes (pathOf actual) :=
  (witness fits).far arrived (opposite fits)

theorem early_joins (j : Nat) :
    (run actual.physical blankWalk ({t0} + Certificate.ticks {duration} j)).head =
      ⟨({x0}-2*(j:Int),{y0}+2*(j:Int)),(0,1)⟩ := by
  rw [(witness fits).start_join arrived (by decide : 128≤{duration}) duration]
  change Pose.shift ⟨({x0},{y0}),(0,1)⟩ (NW.shift layout j j)=_
  simp [Pose.shift,NW,Corner.shift,layout,signed,span,add] <;> omega

theorem partial_time (j : Nat) : partialRun j j={mark}+{extra}*j := by
  unfold partialRun
  omega

theorem later_joins (k : Nat) :
    (run actual.physical blankWalk ({landing}+Certificate.ticks 16316 k)).head =
      ⟨({xm+sign*2*later}{moveX}2*(k:Int),{ym+2*later}+2*(k:Int)),({xd},{yd})⟩ := by
  have eq : {landing}+Certificate.ticks 16316 k=
      {t0}+(Certificate.ticks {duration} (k+{later})+partialRun (k+{later}) (k+{later})) := by
    rw [partial_time]
    unfold Certificate.ticks
    grind
  rw [eq,(witness fits).marker arrived (by decide : 128≤{duration}) duration
    (partialRun_verified fits)]
  change Pose.shift ⟨({xm},{ym}),({xd},{yd})⟩ (Corner.shift {corner} layout (k+{later}) (k+{later}))=_
  simp [Pose.shift,{'NW,' if corner=='NW' else ''}Corner.shift,layout,signed,span,add] <;> omega

theorem later_start :
    (run actual.physical blankWalk {landing}).head =
      ⟨({xm+sign*2*later},{ym+2*later}),({xd},{yd})⟩ := by
  simpa [Certificate.ticks] using later_joins 0

theorem prepared_family (w : Word) (h : Compatible w) :
    ∃ seeds : Nat → State Nat,
      (∀ i,Certificate.Opposite.FiniteSeed 0 (seeds i).tape) ∧
      (∀ i z,(seeds i).tape z < w.length) ∧
      (∀ i,(seeds i).head.dir=(0,1)) ∧
      ∀ i j,i<j → ¬ Similar (fun t => (run w.physical (seeds i) t).head.loc)
                           (fun t => (run w.physical (seeds j) t).head.loc) :=
  w.transport_family (witness h) rfl (opposite h)

end StripMotion.{name}
#print axioms StripMotion.{name}.blank_approach
#print axioms StripMotion.{name}.escapes
#print axioms StripMotion.{name}.early_joins
#print axioms StripMotion.{name}.later_joins
#print axioms StripMotion.{name}.later_start
#print axioms StripMotion.{name}.prepared_family
''')
    print(name,t0,duration,area0,len(points),len(pieces),extra)
    return '\n'.join(lines)

if __name__=='__main__':
    for name in CASES:
        result=proof(name)
        target=ROOT/(name+'.lean')
        if '--check'in sys.argv:assert result==target.read_text()
        else:target.write_text(result)

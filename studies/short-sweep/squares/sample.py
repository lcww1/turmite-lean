"""Certify the 16 physical checkpoints inside the enlarged strips."""
import re, sys, csv
from generate import CASES, V, ROOT, proof

def chain(items,op='Tallied.join'):
    result=items[0]
    for term in items[1:]:result=f'({op} {result} {term})'
    return result

def sample(name):
    n,T,d,box,_,m,offset,landing=CASES[name]
    left,right,bottom,top=box
    segments=re.findall(r'theorem seg(\d+) : band.segment \((.*?)\) s\d+ s\d+ (\d+)=true',proof(name))
    assert len(segments)==17
    word='LLLR'+'L'*(n-5)+'R'
    x=y=h=k=fresh=0
    trace=[]
    for t in range(T+d+1):
        bit=8*((y-bottom)*(right-left+1)+x-left)
        c=(k>>bit)&255
        if t>=T:trace.append((x,y,h,k,c,fresh))
        fresh+=(c==0)
        k+=1<<bit
        h=(h+(1 if word[c%n]=='R' else -1))%4
        x+=V[h][0];y+=V[h][1]
    blocks=[]
    t=0
    for idx,sec,size in segments:
        i=int(idx)
        dur=int(size)
        cost=trace[t+dur][5]-trace[t][5]
        fixed=sec.startswith('.fixed')
        vertex=sec[7:] if fixed else None
        factor='' if fixed else '(a+1)*' if sec.startswith('.horizontal') else '(b+1)*'
        blocks.append((t,dur,cost,sec,vertex,factor))
        t+=dur
    assert t==d
    with (ROOT/'samples.csv').open() as f:
        checks=[q for q in csv.DictReader(f) if q['rule']==word]
    assert [int(q['t'])for q in checks]==[10**i for i in range(6,13)]+[8*10**12]
    lines=[]
    put=lines.append
    put(f'''import Sample
import Measured{n}

/-!
# Eight finite samples of {word}

Each theorem counts the full visited set, including a terminal virgin site,
and identifies the exact pose and current physical colour.
-/
namespace StripMotion.{name}
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
''')
    proved=[]
    prefixes=set()
    for row in checks:
        t=int(row['t'])
        x,y,h=map(int,[row[k] for k in ('x','y','h')])
        area=int(row['visited'])
        dx,dy=V[h]
        j=0
        while T+(d-128)*(j+1)+128*(j+1)**2<=t:j+=1
        part=t-(T+(d-128)*j+128*j**2)
        for i,(start,dur,cost,sec,vertex,factor) in enumerate(blocks):
            cap=dur*(1 if vertex else j+1)
            if part<cap:break
            part-=cap
        ix,r=divmod(part,dur)
        assert vertex is None
        if i not in prefixes:
            prefix=blocks[:i]
            times=' + '.join(c+str(a)for _,a,_,_,_,c in prefix)
            costs=' + '.join(c+str(b)for _,_,b,_,_,c in prefix)
            checks0=[f'(band.tally fits seg{q} cost{q})'for q in range(i)]
            put(f'''def time{i} : Duration := fun {'a' if '(a+' in times else '_a'} {'b' if '(b+' in times else '_b'} => {times}
def gain{i} : Duration := fun {'a' if '(a+' in times else '_a'} {'b' if '(b+' in costs else '_b'} => {costs}
theorem until{i} :
    Tallied layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      {prefix[-1][4]} (Packed.inflate frame s{i}) time{i} gain{i} := by
  exact {chain(checks0)}
''')
            prefixes.add(i)
        nx,ny,nh,code,c,pre=trace[start+r]
        assert h==nh
        assert int(row['old'])==c
        change=pre-trace[start][5]
        packed=f'⟨⟨({nx},{ny}),({dx},{dy})⟩,{hex(code)}⟩'
        put(f'''def probe{t} : Packed := {packed}

theorem sample{t} : Sample actual {t} {area} ⟨({x},{y}),({dx},{dy})⟩ {c} := by
  have target : Packed.replay frame band.v band.high (band.valid ({sec})) {r} s{i} =
      some probe{t} := by decide +kernel
  have cost : Packed.bumpCount frame band.v {r} s{i}={change} := by decide +kernel
  have read := band.probe fits seg{i} cost{i} (j:={j}) (i:={ix}) (by decide)
    (by decide : {r}<{dur}) target cost
  exact (witness fits).sample arrived (by decide : 128≤{d}) duration until{i} (prior {j})
    read (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
        proved.append((row,j,i))
    put(f'end StripMotion.{name}')
    for row,j,i in proved:put(f'#print axioms StripMotion.{name}.sample{row["t"]}')
    return '\n'.join(lines)+'\n',proved,blocks,trace

if __name__=='__main__':
    for name,(n,*_) in CASES.items():
        result,_,_,_=sample(name)
        target=ROOT/f'Samples{n}.lean'
        if '--check' in sys.argv:assert result==target.read_text()
        else:target.write_text(result)

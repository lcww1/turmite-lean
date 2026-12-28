"""Check the prospective layer-20 forecast and compare two fixed estimators."""
from verify import rows,layer,grid,prefix
from pathlib import Path
from fractions import Fraction
import sys,struct,re
if not __debug__:raise RuntimeError("require assertions")
base=Path(sys.argv[1])
d=base/'transfer'
def details(word):
    return {a['r']:a for a in rows(base/word/'terminal.csv')}
a=details('llrrl');b=details('lrrll');c=details('transfer')
assert b[20]['T']==2**38 and b[20]['visits']==1161720 and not b[20]['firstHeavy']
T=11*2**35
assert sum(u['visits'] for u in c.values())==T
A=a[20]['firstHeavy']
assert A==185845635764
newgoals=list(rows(d/'records.csv'))
R=45+len(newgoals)
assert [z['R'] for z in newgoals]==list(range(46,R+1))
grids=grid(d/'grid.csv')
vis=list(rows(d/'layers.csv'))
for z in newgoals:
    i=z['R'];t=z['T']
    assert max(abs(z['x']),abs(z['y']))==i and 2**38<t<=T
    assert len(grids[i])==(2*i+1)**2 and sum(grids[i].values())%5==t%5
    vs={u['r']:u for u in vis if u['R']==i}
    assert sum(u['visits'] for u in vs.values())==t
    for r in range(i+1):layer(r,t,i,vs[r],4)
    assert vs[z['quarter']]['visits']==z['visits']
for r in range(R+2):
    layer(r,T,R,c[r],4)
    if r in b:
        assert c[r]['visits']>=b[r]['visits']
        if b[r]['firstHeavy']:assert b[r]['firstHeavy']==c[r]['firstHeavy']
x,y,heading,k,board=struct.unpack('<iiii16384s',(d/'end.bin').read_bytes())
assert max(board)<5 and sum(board)%5==T%5 and not k
last=list(rows(d/'checkpoints.csv'))[-1]
assert list(last.values())==[T,R,x,y,heading,prefix(c)]
log=(d/'replay.txt').read_text()
assert f'p=2 moves={T} blocks=393216 maxRadius={R}' in log and f'end={x},{y},{heading} matched' in log
target=b[20]['threshold']+1
prediction=Fraction(A*target,a[20]['threshold']+1)
simple=Fraction(2**38*target,b[20]['visits'])
assert f'{float(prediction):.3f}' in (d/'plan.txt').read_text()
actual=c[20]['firstHeavy']
print('Fresh moves',T-2**38,'end',last,'new records',newgoals)
print('Visits at end',c[20]['visits'],'needed',target,'first ready',actual or 'not yet')
if actual:
    assert 2**38<actual<=T
    for label,v in [('Transferred phase-1 clock',prediction),('Constant phase-2 rate',simple)]:
        print(f'{label}: {float(v):,.3f} moves. Actual minus prediction {float(actual-v):+,.3f}, {float((actual-v)*100/v):+.6f}%')
    print('1% criterion', 'PASS' if 100*abs(actual-prediction)<=prediction else 'FAIL')
else:print('1% criterion FAIL, beyond the upper end of the forecast interval')
print('Continuous ready prefix',prefix(c),'covers quarter through',prefix(c)*4)

if actual:
    sample,=rows(d/'crossing.csv')
    start,count=sample['start'],sample['prior']
    x,y,dirn,pad,raw=struct.unpack('<iiii16384s',(d/'crossing-start.bin').read_bytes())
    assert start%262144==0 and sample['length']==262144 and not pad and count<target
    state=bytearray(raw);observed=None
    for j in range(sample['length']):
        if max(abs(x+(0,0,1,1)[dirn]),abs(y+(0,1,1,0)[dirn]))==20:
            count+=1
            if count==target:
                observed=start+j+1
                print('Qualifying pre-turn pose',x,y,dirn,'move',observed)
        i=(64+y)*128+x+64
        turn='LRRLL'[state[i]]
        state[i]=(state[i]+1)%5
        dirn=(dirn+(1 if turn=='R' else -1))%4
        x+=(0,1,0,-1)[dirn];y+=(1,0,-1,0)[dirn]
    assert count==sample['after'] and observed==actual
    assert struct.pack('<iiii16384s',x,y,dirn,0,state)==(d/'crossing-end.bin').read_bytes()
    print('Crossing block, visit index and endpoint verified independently.')

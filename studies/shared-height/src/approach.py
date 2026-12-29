"""Forward tests from the observed column. These 53 starts are conditional
geometries, never presented as visits of the physical walk."""
import csv,sys,io
from pathlib import Path
if not __debug__:raise RuntimeError("enable assertions")
D=Path(__file__).resolve().parents[1]/'evidence'
raw=(D/'lrrll/block-13477353406464-end.bin').read_bytes()[16:]
assert len(raw)==16384
def col(x,y):return raw[(y+64)*128+x+64]
assert all(col(-54,y)==0 for y in range(-64,64))
assert all(col(-53,y)==(3 if -22<=y<=27 else int(y==-23 or 28<=y<=32)) for y in range(-64,64))
exits=[]
out=io.StringIO();w=csv.writer(out,lineterminator='\n')
w.writerow(['initialY','xAfterTwo','yAfterTwo','heading','landingPrefix','firstWrongOffset','differentPosition'])
for start in range(-52,53,2):
 x,y,d=-53,start,3;grid=bytearray(raw)
 def step():
    global x,y,d
    i=128*(y+64)+x+64
    c=grid[i];grid[i]=(c+1)%5
    letter='LRRLL'[c];d=(d+(1 if letter=='R' else -1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
    return letter
 step();step();land=(x,y,'NESW'[d])
 if x==-54:
    exits.append((start,land))
    letters=''
    for k in range(112):
        letter=step();letters+=letter
        if letter!='LLRR'[k%4]:break
    assert (start,k,x,y,d) in [(32,11,-52,27,1),(-22,2,-53,-23,0)]
    w.writerow([start,*land,letters,k,k+1])
 else:
    assert x==-52 and d==1
    w.writerow([start,*land,'','',''])
assert exits==[(-22,(-54,-23,'W')),(32,(-54,33,'W'))]
p=D/'approaches.csv'
if '--write' in sys.argv:p.write_text(out.getvalue())
assert p.read_text()==out.getvalue()
print('Conditional immediate exits from 53 even rows',exits)

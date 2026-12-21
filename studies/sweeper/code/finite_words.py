from collections import defaultdict
import csv
tiles=defaultdict(list)
for a,b,i,x,z,h,c in list(csv.reader(open('sweeper/inputs/tiles.csv')))[1:]:tiles[int(a),b].append((int(x),int(z),int(c)))
def stages(n):
    q=n%3
    for name,ids in [('start',[0]),('down',range(n)),('bottom',[n]),('up',reversed(range(n))),('finish',[0])]:
        for j in ids:
            for r,(x,z,c) in enumerate(tiles[q,name]):
                yield name,j,r,x,2*j+z,c
def allsets(n):
 b=set()
 for m in range(n+7,n-1,-1):
  for a,i,r,x,z,c in reversed(list(stages(m))):
   (b.add if c else b.discard)((x-3*(m-n),z-(m-n)))
   if m==n and r==0:yield a,i,set(b)
def split(n):
 a=9;b=n-9
 data={(s,i):u for s,i,u in allsets(n)}
 s0=data['start',0]
 s1=data['down',a];s2=data['down',b];s3=data['up',b-1];s4=data['up',a-1]
 s5={(x-3,z-1) for x,z in next(u for s,i,u in allsets(n+1) if s=='start')}
 def top(u,h=18):return {(x,z) for x,z in u if z<h}
 def bot(u,h=-18):return {(x,z-2*n) for x,z in u if z>=2*n+h}
 assert bot(s0)==bot(s1)
 assert top(s1)==top(s2)==top(s3)==top(s4)
 assert bot(s3)==bot(s4)==bot(s5)
 return [top(s0,19),top(s1),top(s5),bot(s0,-17),bot(s3)]
def power(t,sign):
 return tuple(max(i*x+sign*z for x,z in t) for i in [1,-1])
# Generate candidates only. The kernel proves every map and every slot.
from pathlib import Path
import sys
out=Path(sys.argv[1])
base="""namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
"""
def fmt(t):return '['+', '.join('(%d,%d)'%p for p in sorted(t))+']'
def form(v):return '['+',\n'.join('⟨%s,%d,%d,%d⟩'%p for p in v)+']'
def emit(name,dep,text):
 (out/(name+'.lean')).write_text(''.join('import '+d+'\n' for d in dep)+base+text+'\nend Sweeper.Memory.Back\n')
r=lambda z:{(1,z),(2,z)}
l=lambda z:{(-2,z),(-1,z)}
p=lambda z:r(z)|{(-1,z),(0,z)}
m=lambda z:r(z)|l(z)
bounds=[]
for q in range(3):
 n=q+60
 a,b,c,d,e=split(n)
 assert (d,e)==tuple(split(60)[3:])
 bounds.append((a,b,c))
text='def southA : List Site := '+fmt(d)+'\ndef southB : List Site := '+fmt(e)+'\n'
for j,t in enumerate(['northA','northB','northC']):
 text+='def '+t+' : Nat → List Site\n'
 for q in range(3):text+='  | '+(str(q) if q<2 else '_')+' => '+fmt(bounds[q][j])+'\n'
text+='def northP (q : Nat) : Int := 45-q\n'
emit('Sites',['Params'],text)
for q,(a,b,c) in enumerate(bounds):
 word=list(stages(q+60))
 w=[(x,z,h) for st,i,r0,x,z,h in word if st=='start' or st=='down' and i<9]
 y=[(x,z-2*(60+q),h) for st,i,r0,x,z,h in word if st=='bottom' or st in ['down','up'] and i>=51+q]
 z=[(x,z,h) for st,i,r0,x,z,h in word if st=='finish' or st=='up' and i<9]
 sz=len(b)
 assert power(b,-1)==(45-q,24)
 blocks=[
  ('A','aSpec',f'firstWord {q}',f'northA {q}',f'northB {q} ++ rowP 18',w,a,b|p(18),'top',-3,40,40,19,15),
  ('D','dSpec','dropTile','downPre','downPost',tiles[q,'down'],p(0)|r(1)|r(2),m(0)|m(1)|p(2),'mid',sz-43,45-q,24,19,15),
  ('B','bSpec',f'floorWord {q}','rowP (-18) ++ southA','southB',y,p(-18)|d,e,'bottom',sz-144,45-q,24,40,40),
  ('U','uSpec','riseTile','upPre','upPost',tiles[q,'up'],m(0)|m(1),l(0)|l(1),'mid',sz-39,45-q,24,17,19),
  ('C','cSpec',f'lastWord {q}',f'northB {q}',f'northC {q}',z,b,c,'top',1,40,40,17,19)]
 for i,spec,wname,start,end,word,pre,post,band,add,pa,ma,pb,mb in blocks:
    v=[];s=set(post)
    for x,z,col in word[::-1]:
       (s.add if col else s.discard)((x,z))
       slot=(band,add+len(s),max(pa-x,ma+x)+z,max(pb-x,mb+x)-z)
       assert min(slot[1:])>=0,slot
       v.append(slot)
    assert pre==s,(q,i,len(pre),len(s),sorted(s^pre)[:8])
    if i in 'DBU':spec+=f' (northB {q}).length (northP {q})'
    name=i+str(q)
    text=f'def positions{name} : List Slot := '+form(v[::-1])+'\n'
    text+=f'theorem ok{name} : verify ({spec}) ({wname}) ({start}) ({end}) positions{name} := by decide +kernel\n'
    emit('Replay'+name,['Sites'],text)
families='ADBUC'
text=''
for i in families:
 text+=f'def list{i} : Nat → List Slot\n  | 0 => positions{i}0\n  | 1 => positions{i}1\n  | _ => positions{i}2\n'
text+='def fresh (q : Nat) : Table := [listA q,listD q,listB q,listU q,listC q]\n'
for i,spec,wname,start,end,band in [
 ('A','aSpec','firstWord q','northA q','northB q ++ rowP 18','top'),
 ('D','dSpec','dropTile','downPre','downPost','mid'),
 ('B','bSpec','floorWord q','rowP (-18) ++ southA','southB','bottom'),
 ('U','uSpec','riseTile','upPre','upPost','mid'),
 ('C','cSpec','lastWord q','northB q','northC q','top')]:
 if i in 'DBU': spec+=' (northB q).length (northP q)'
 text+=f'''
theorem proof{i} (q : Nat) (hq : q<3) : verify ({spec}) ({wname}) ({start}) ({end}) (list{i} q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact ok{i}0
  · exact ok{i}1
  · exact ok{i}2

theorem zone{i} (q : Nat) (hq : q<3) (s : Slot) (m : s∈list{i} q) : s.zone={band} := by
  have h : (list{i} q).all (fun a => decide (a.zone={band})) := by
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s m)
'''
text+='''
theorem certified (q : Nat) (hq : q<3) : cert (fresh q) (constants q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
'''
emit('Packages',['Seams']+['Replay'+i+str(q) for q in range(3) for i in families],text)

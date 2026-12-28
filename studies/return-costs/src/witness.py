from pathlib import Path
import csv,collections
src=Path(__file__).resolve().parent
e=src.parent/'evidence'
s=(src/'lift.lean.in').read_text()
code=1
for _,_,x,y,d,c in list(csv.reader((e/'trace198.csv').open()))[1:]:
 if int(x)>=0:code=320*code+int(x)*160+int(y)*20+5*int(d)+int(c)
s+=f'\ndef exterior : Nat := {code}\n'
for n in (198,202):
 rows=list(map(int,(e/f'rows{n}.txt').read_text().split()))
 log=list(csv.reader((e/f'trace{n}.csv').open()))[1:]
 table=collections.Counter((int(x)+1)*26+int(y)+8 for _,_,x,y,d,c in log)
 b=sum(5**i*(v%5) for i,v in table.items())
 s+=f"""
def starts{n} : List Int := {rows}
def board{n} : Nat := {b}
theorem witness{n} : run {len(log)} starts{n} = some (board{n},exterior) := by decide +kernel
theorem result{n} : starts{n}.length = {n} ∧ starts{n}.all (fun r => r%2 == 0) = true ∧
    losses board{n} = ({-17 if n==198 else -13},10,4) ∧ gross board{n} = 39 := by decide +kernel
"""
s+='\nend TurmiteLean.Highways.Lift\n'
(src/'Lift.lean').write_text(s)

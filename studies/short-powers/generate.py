"""Generate untrusted numbered states. Every transition and bit is checked in Lean."""
from pathlib import Path
import sys

roots = "LRL LRR LRLL LRRR LLLRR LLRRL LLRRR LRRLL LRRRL".split()

def generate(word):
    t = x = y = d = board = trace = 0
    n = 65536 + 128
    step = 1024
    points = []
    while t < n:
        a = min(step, n - t)
        for _ in range(a):
            assert -64 < x < 63 and -64 < y < 63
            off = 3 * ((x+64)*128 + y+64)
            c = (board >> off) & 7
            d = (d + (1 if word[c] == 'R' else 3)) % 4
            board += (((c+1) % len(word))-c) << off
            x += (0,1,0,-1)[d]
            y += (1,0,-1,0)[d]
            trace |= (d >> 1) << t
            t += 1
        points.append((t,a,(x+64)*128+y+64,d,board))
    letters = ",".join(".left" if ch=="L" else ".right" for ch in word)
    name = "TurmiteLean.Highways.Short.Check" + word
    with open("Check"+word+".lean","w") as f:
        print(f"""import Scan
namespace {name}
open Scan Memory
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option Elab.async false
def literal : Word := ⟨[{letters}],by decide⟩
def bits : Nat := packed% "{trace:x}"
theorem path0 : Scan.At literal bits 0 start := initial _ _""",file=f)
        prev="start"
        for j,(t,count,i,d,a) in enumerate(points,1):
            print(f"""def p{j} : Point := ⟨{i},{d},packed% "{a:x}"⟩
theorem path{j} : Scan.At literal bits {t} p{j} :=
  sound (n:={count}) (p:={prev}) (q:=p{j}) (t:={t-count}) (by decide) (by decide +kernel) path{j-1}""",file=f)
            prev="p"+str(j)
        print(f"""
theorem unique_end : Unique literal 65664 128 65536 :=
  bound (q:=65536) (k:=128) path{len(points)} (by decide +kernel)

theorem lower_bound {{a p : Nat}} {{v : Cell}} (tr : Translates literal blank a p v) (hp : 0<p) :
    65536<a+p := by
  by_cases h : p≤65536
  · have := onset unique_end tr hp h
    omega
  omega

theorem power_bound {{a p k : Nat}} {{v : Cell}} {{hk : 0<k}}
    (tr : Translates (power literal k hk) blank a p v) (hp : 0<p) :
    65536<a+p :=
  lower_bound ((same_translation _ _ _ _ _ _).mp tr) hp

#print axioms lower_bound
#print axioms power_bound
end {name}""",file=f)

if __name__=="__main__":
    for w in sys.argv[1:] or roots:
        assert w in roots
        generate(w)

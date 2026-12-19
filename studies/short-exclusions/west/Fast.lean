import PackedHex
import TurmiteLean.Highways.GrowingStrips.West
namespace TurmiteLean.Highways.GrowingStrips.West
set_option maxRecDepth 131072
set_option maxHeartbeats 30000000
set_option Elab.async false

structure Checkpoint where
  i : Nat
  d : Nat
  tape : Nat
  deriving DecidableEq

def label (a i : Nat) := (a >>> (3*i))%8
def inc (a i : Nat) := if label a i == 7 then a - (7 <<< (3*i)) else a + (1 <<< (3*i))
def rotate (d c : Nat) := (d+(if c==2 || c==3 || c==5 then 1 else 3))%4
def offset (i d : Nat) := if d==0 then i+1 else if d==1 then i+320 else if d==2 then i-1 else i-320

def steps : Nat → Nat → Nat → Nat → Option Checkpoint
  | 0,i,d,a => some ⟨i,d,a⟩
  | n+1,i,d,a =>
    if i<320 || i>=100480 || i%320==0 || i%320==319 then none
    else
      let h := rotate d (label a i)
      steps n (offset i h) h (inc a i)

def check (n : Nat) (p q : Checkpoint) := decide (steps n p.i p.d p.tape=some q)
end TurmiteLean.Highways.GrowingStrips.West

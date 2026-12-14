import TurmiteLean.Highways.SingleRight.LocalReuse
import TurmiteLean.Highways.SingleRight.Interpolate

/-!
# Transferring a winning corner across different rule lengths

Encode a small distance directly and a large one by its deficit from
reset. A matching code triple suffices to reuse a comparison result.
All elapsed times and writes still use the target's actual distances.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

open Interval

/-- Here s is the reset distance, one less than the rule length. -/
def code (s x : Nat) := if 2*x < s+1 then 2*x else 2*(s-x)+1

def recover (s i : Nat) := if i%2 = 0 then i/2 else s-i/2

theorem roundtrip {s x : Nat} (h : x ≤ s) : recover s (code s x) = x := by
  unfold recover code
  split <;> split <;> omega

theorem compare {s t a b x y : Nat}
    (p : a ≤ s) (q : b ≤ s) (r : x ≤ t) (w : y ≤ t)
    (e : code s a = code t x) (f : code s b = code t y) :
    a ≤ b ↔ x ≤ y := by
  unfold code at e f
  split at e <;> split at e <;> split at f <;> split at f <;> omega

def signature (m : Nat) (v : Four) :=
  (code (m+1) v.a,code (m+1) v.b,code (m+1) v.c)

theorem transfer {m n : Nat} {v w : Four} (hv : v.bound m) (hw : w.bound n)
    (d : v.d = m+1) (e : w.d = n+1) (matchKey : signature m v = signature n w)
    {i : Index} (known : Wins v i) : Wins w i := by
  simp only [signature,Prod.mk.injEq] at matchKey
  obtain ⟨a,b,c⟩ := matchKey
  obtain ⟨va,vb,vc,_⟩ := hv
  obtain ⟨wa,wb,wc,_⟩ := hw
  have ab := compare va vb wa wb a b
  have ac := compare va vc wa wc a c
  have bc := compare vb vc wb wc b c
  cases i <;> simp only [Wins] at known ⊢ <;> omega

/-- A cached index from a different length and orientation is enough.
The two grids may have completely different histories. -/
theorem reuseAcross {m n o p : Nat} {x y : Grid}
    (a : Exact m o x) (b : Exact n p y) (hm : m+1 < 4096) (hn : n+1 < 4096)
    (ox : (advance m x).ok = true) (oy : (advance n y).ok = true)
    (same : signature m (view m (advance m x)) = signature n (view n (advance n y)))
    {i : Index} (known : Wins (view m (advance m x)) i) :
    let z := advance n y
    sweep (n+1) z.h (view n z) = formula (n+1) z.h (view n z) i :=
  compute (transfer (view_bound (a.advanced hm ox).valid)
    (view_bound (b.advanced hn oy).valid) (fourth a.valid hm ox)
    (fourth b.valid hn oy) same known) _ _

/-- Equal winners alone cannot justify copying a physical clock. -/
theorem clock_example :
    let x : Four := ⟨1,3,4,8⟩
    let y : Four := ⟨2,3,4,8⟩
    (sweep 8 .north x).heading = (sweep 8 .north y).heading ∧
    (sweep 8 .north x).moves ≠ (sweep 8 .north y).moves := by decide

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick

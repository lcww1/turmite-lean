import Profiles
namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def face (s : Nat) := [fa,fb,fc,fd,fe,ff,fg,fh].getD s fa
abbrev Trace := List Event
def Legal (s : Nat) (h : Trace) := History (face s) (face s).root h

-- Squares 0,1 form the first block. Corners and visit indices start at zero.
structure Contact where
  a : Nat
  i : Nat
  b : Nat
  j : Nat
  n : Nat
  deriving DecidableEq
def contacts : List Contact := [
  ⟨0,1,1,3,11⟩,⟨0,3,1,1,11⟩,⟨2,1,3,3,16⟩,⟨2,3,3,1,16⟩,
  ⟨4,1,5,3,11⟩,⟨4,3,5,1,11⟩,⟨6,1,7,3,6⟩,⟨6,3,7,1,6⟩,
  ⟨0,2,3,0,16⟩,⟨1,2,2,0,11⟩,⟨2,2,5,0,11⟩,
  ⟨3,2,4,0,16⟩,⟨4,2,7,0,11⟩,⟨5,2,6,0,6⟩]
abbrev Place := Contact × Nat
def places : List Place := contacts.flatMap fun c => (List.range c.n).map fun t => (c,t)
theorem dimensions : contacts.length = 14 ∧ places.length = 159 ∧
    contacts.all (fun c => c.a < 8 && c.b < 8 && c.a != c.b && c.i < 4 && c.j < 4 &&
      (event (face c.a).finalKey c.i).t == c.n &&
      (event (face c.b).finalKey c.j).t == c.n) = true := by decide +kernel

abbrev Weights := List (Place × Int)
def Allowed (w : Weights) := ∀ p ∈ w, p.1 ∈ places
def demand (w : Weights) := (w.map Prod.snd).sum
def norm (w : Weights) := (w.map fun z => (z.2.natAbs : Int)).sum
def total (u : Nat → Int) : Int := u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7

def hit (s : Nat) (p : Place) (e : Event) : Int :=
  if e.inside && e.t == p.2 && ((s == p.1.a && e.i == p.1.i) ||
      (s == p.1.b && e.i == p.1.j)) then 1 else 0
def arrivals (s : Nat) (h : Trace) (p : Place) := (h.map (hit s p)).sum
def dot (w : Weights) (u : Place → Int) : Int := (w.map fun z => z.2 * u z.1).sum
def value (w : Weights) (s : Nat) (h : Trace) := dot w (arrivals s h)
def Caps (w : Weights) (u : Nat → Int) := ∀ s, s < 8 → ∀ h, Legal s h → value w s h ≤ u s
def Matching (hs : Nat → Trace) := ∀ p ∈ places, total (fun s => arrivals s (hs s) p) = 1

theorem demand_eq (w : Weights) (ok : Allowed w) (hs : Nat → Trace) (m : Matching hs) :
    total (fun s => value w s (hs s)) = demand w := by
  induction w with
  | nil => simp [total,value,dot,demand]
  | cons z w ih =>
    have h := congrArg (fun x => z.2*x) (m _ (ok z (by simp)))
    specialize ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    simp only [total,Int.mul_add,Int.mul_one] at h
    simp only [total,value,dot,demand,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem below {w u} (b : Caps w u) (hs : Nat → Trace)
    (leg : ∀ s, s < 8 → Legal s (hs s)) : total (fun s => value w s (hs s)) ≤ total u := by
  have h (s) (l : s < 8) := b s l _ (leg s l)
  unfold total
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add
    (Int.add_le_add (Int.add_le_add (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide)))
    (h 3 (by decide))) (h 4 (by decide))) (h 5 (by decide))) (h 6 (by decide))) (h 7 (by decide))
end Four

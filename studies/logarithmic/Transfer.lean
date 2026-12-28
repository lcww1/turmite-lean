module
public import Order
public import Atlas
@[expose] public section

namespace Transfer
open Ant

-- Change the south-positive y sign and mirror east/west for complemented words.
def reflect (p : P) : Atlas.Point := (-p.1,-p.2)
def heading : Dir → Atlas.Heading
 | .N => .N | .E => .W | .S => .S | .W => .E
def image (w : String) (u : World) : Atlas.State :=
 ⟨reflect u.p, heading u.d, fun q => u.v (reflect q) % w.toList.length⟩

theorem invol (p : P) : reflect (reflect p) = p := by simp [reflect]
theorem reflNorm (p : P) : Atlas.norm (reflect p) = norm p := by
 simp [Atlas.norm,reflect,norm]
theorem reflHome (p : P) (d : Dir) :
 Atlas.ne (reflect p) (heading d) = (0,0) ↔ nw p d = (0,0) := by
 cases d <;> simp [Atlas.ne,nw,reflect,heading,Prod.ext_iff] <;> omega

variable [c : Clock]
def compatible (w : String) :=
 ∀ n : Nat, w.toList[n % w.toList.length]? = some 'L' ↔ c.label n < 3

theorem commute {w : String} (h : compatible w) (u : World) :
 Atlas.step w (image w u) = image w (Ant.step u) := by
 have dir : (if w.toList[u.v u.p % w.toList.length]? = some 'L'
     then Atlas.turnL (heading u.d) else Atlas.turnR (heading u.d)) = heading (out u) := by
   simp only [h (u.v u.p),out,phase]
   split <;> rename_i hd <;> simp [hd] <;> cases u.d <;> rfl
 have move (d : Dir) : Atlas.advance (reflect u.p) (heading d) = reflect (go u.p d) := by
   cases d <;> simp [Atlas.advance,reflect,heading,go,Prod.ext_iff] <;> omega
 simp only [Atlas.step,image,invol,dir,move,step]
 congr 1
 funext q
 by_cases e : q = reflect u.p
 · subst q; simp [invol,Nat.mod_add_mod]
 · have no : reflect q ≠ u.p := fun eq => e (by rw [← eq,invol])
   simp [e,no]

theorem trajectory {w : String} (h : compatible w) (t : Nat) :
 Atlas.run w t = image w (Ant.run t) := by
 induction t with
 | zero => simp [Atlas.run,run,image,reflect,heading]
 | succ t ih => rw [Atlas.run,ih,commute h,Ant.run]

theorem matchesRecord {w : String} (h : compatible w) (t : Nat) :
 Atlas.record w t = Ant.record t := by
 induction t with
 | zero => rfl
 | succ t ih => rw [Atlas.record,Ant.record,ih,trajectory h]; exact congrArg _ (reflNorm _)

theorem matchesHome {w : String} (h : compatible w) (t : Nat) :
 Atlas.home w t = Ant.home t := by
 induction t with
 | zero => rfl
 | succ t ih => simp only [Atlas.home,Ant.home,ih,trajectory h,image,reflHome,face]; split <;> simp_all

theorem grow {w : String}
 (ok : 0 < w.toList.length ∧ ∀ x ∈ w.toList, x = 'L' ∨ x = 'R')
 (h : compatible w) : Atlas.Growth w := by
 have b (T : Nat) (ht : 1 ≤ T) := Ant.binaryOrder T ht
 refine ⟨ok,?_,Atlas.noHighway ?_⟩
 · intro T ht
   rw [matchesRecord h,matchesHome h]
   have := b T ht
   have := Ant.homeBound T
   omega
 · intro T ht
   rw [matchesRecord h]
   exact (b T ht).2

#print axioms trajectory
#print axioms grow
end Transfer

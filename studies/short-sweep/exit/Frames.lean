import Reset
import History

/-!
# Exact snapshots at arbitrary numbers of complete periods

Reading and head follow from the colour mask. The inclusive area also
uses the prior-departure flags and the total recorded at the anchor.
-/
namespace TurmiteLean.Highways.Reserve

theorem Lap.frame {P : Cell → Prop} {ref : Walk} (a : Lap P ref)
    {T : Nat} (entry : Agree P ref (orbit word T)) (k i : Nat) (hi : i<1580) :
    (orbit word (T+(1580*k+i))).observe=move k (run ref i).head.observe := by
  rw [orbit_execute]
  have eq := (a.phase (based entry) k i hi).1
  rw [project] at eq
  exact eq

theorem Lap.size {P : Cell → Prop} {ref : Walk} (a : Lap P ref)
    {T : Nat} (entry : Aligned P ref (run launch T) 0) (k i : Nat) (hi : i<1580) :
    Area (T+(1580*k+i))=fresh launch T+196*k+fresh ref i+charge (run ref i) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    unfold Area
    rw [Nat.add_assoc,fresh_add]
    have inside : On P ref (i+1) := fun j hj => a.safe j (by omega)
    rw [(entry.replay inside).2,fresh_next,Nat.add_assoc]
  | succ k ih =>
    rw [show T+(1580*(k+1)+i)=T+(1580*k+i)+1580 by omega,a.history entry,ih]
    omega

namespace Zone
variable {b : Zone} {p q : Packed} {i T t : Nat}

theorem reading_at (a : Lap b.Scope (b.expand p))
    (hit : Agree b.Scope (b.expand p) (orbit word T))
    (leg : b.Leg p q i) (k : Nat) (hi : i<1580)
    (eq : T+(1580*k+i)=t) {v : Reading} (value : move k (b.expand q).head.observe=v) :
    (orbit word t).observe=v := by
  rw [←eq,a.frame hit k i hi,leg.destination,value]

theorem size_at (a : Lap b.Scope (b.expand p))
    (hit : Aligned b.Scope (b.expand p) (run launch T) 0)
    (leg : b.Leg p q i) (k : Nat) (hi : i<1580)
    (eq : T+(1580*k+i)=t) {B result : Nat}
    (prior : fresh launch T=B)
    (value : B+196*k+(q.found-p.found)+charge (b.expand q)=result) :
    HasSize (Territory t) result := by
  have formula:=a.size hit k i hi
  rw [leg.destination,prior] at formula
  have count:=leg.cost
  rw [eq] at formula
  have full : Area t=result := by omega
  rw [←full]
  exact area_cardinality _

end Zone
end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.Zone.reading_at
#print axioms TurmiteLean.Highways.Reserve.Zone.size_at

import Order
namespace Sweeper.Memory

theorem afterBurn (e : Entry) (k : Nat) (h : 63610≤k) :
    Values real (E+k) = Values prepared (I+k) := by
  have live (d : Nat) := matchLive e k d
  have links (d b : Nat) := matchLink e k d b (by omega)
  have radii (d : Nat) := matchDistance e k d
  funext a r g
  apply propext
  simp only [Values,Count,MaxRadius,MaxGap,Peak,Record,live,links,radii]

theorem entranceOnly (e : Entry) (k : Nat) (h : 63610≤k) :
    Values real (D+(I+k)) = Values prepared (I+k) := by
  rw [←Nat.add_assoc,show D+I=E by rfl, afterBurn e k h]

theorem blankGrowth (e : Entry) (t : Nat) (ht : 2*D ≤ t) : OrderAt real t := by
  have low := (timeBounds 60).2
  have cut : 63610+I ≤ D := by decide
  have big : S 60 ≤ D := by unfold D;omega
  have k : 63610 ≤ t-E := by have z : E = D+I := rfl;omega
  have u : t = D+(I+(t-E)) := by have z : E = D+I := rfl;omega
  have f := entranceOnly e (t-E) k
  rw [←u] at f
  unfold OrderAt
  rw [f]
  exact ⟨(preparedOrder _ (by omega : S 60 ≤ I+(t-E))).1,
    fun _ _ _ => rootAll (by omega) (by omega) (by omega)⟩
end Sweeper.Memory
#print axioms Sweeper.Memory.blankGrowth

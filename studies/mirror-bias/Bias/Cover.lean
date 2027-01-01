import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open TurmiteLean.EvenDilation TurmiteLean.Redraw.Percolation

/-- Cover the entire inner square once the failure of any high-traffic
site to feed a prescribed neighbour has been excluded. -/
theorem inner {v : ℤ → ℤ → ℕ} {n T g : ℕ} (hg : 1 ≤ g)
    (root : g^(2*n+1)*T ≤ v 0 0)
    (feed : ∀ x y : ℤ, - (n:ℤ) ≤ x → x ≤ n → 0 ≤ y → y ≤ n →
      ∀ z : ℕ, T ≤ z → g*z ≤ v x y →
      ( (x+y)%2=0 → ∀ u : ℤ, u=x+1 ∨ u=x-1 → z ≤ v u y ) ∧
      ( (x+y)%2=1 → ∀ u : ℤ, 0 ≤ u → u=y+1 ∨ u=y-1 → z ≤ v x u )) :
    ∀ x y : ℤ, -(n:ℤ) ≤ x → x ≤ n → 0 ≤ y → y ≤ n → T ≤ v x y := by
  have p (k : ℕ) : 1 ≤ g^k := one_le_pow₀ hg
  have big (k : ℕ) : T ≤ g^k*T := Nat.le_mul_of_pos_left _ (p k)
  have even (i : ℕ) (hi : i ≤ n) (x y : ℤ) (l : -(i:ℤ) ≤ x) (r : x ≤ i)
      (b : 0 ≤ y) (t : y ≤ i) (e : (x+y)%2=0) : g^(2*(n-i)+1)*T ≤ v x y := by
    induction i generalizing x y with
    | zero => simpa [show x=0 by omega,show y=0 by omega]
    | succ i ih =>
      by_cases o : x=0 ∧ y=0
      · rw [o.1,o.2]
        exact (Nat.mul_le_mul_right T (Nat.pow_le_pow_right hg (by omega : 2*(n-(i+1))+1 ≤ 2*n+1))).trans root
      let a := if x>0 then x-1 else x+1
      let c := if y>0 then y-1 else y+1
      have ha : a=x-1 ∨ a=x+1 := by unfold a;split <;> omega
      have hc : c=y-1 ∨ c=y+1 := by unfold c;split <;> omega
      have ar : -(i:ℤ) ≤ a ∧ a ≤ i := by unfold a;split <;> omega
      have cr : 0 ≤ c ∧ c ≤ i := by unfold c;split <;> omega
      let k := 2*(n-(i+1))+1
      have z := ih (by omega) a c ar.1 ar.2 cr.1 cr.2 (by omega)
      rw [show 2*(n-i)+1=k+1+1 by unfold k;omega,pow_succ',mul_assoc] at z
      have w := (feed a c (by omega) (by omega) (by omega) (by omega)
        _ (big _) z).1 (by omega) x (by omega)
      rw [pow_succ',mul_assoc] at w
      exact (feed x c (by omega) (by omega) (by omega) (by omega)
        _ (big _) w).2 (by omega) y b (by omega)
  intro x y a b c d
  by_cases e : (x+y)%2=0
  · exact (big _).trans (even n le_rfl x y a b c d e)
  let u := if x>0 then x-1 else x+1
  have hu : u=x-1 ∨ u=x+1 := by unfold u;split <;>omega
  have ux : -(n:ℤ) ≤ u ∧ u ≤ n := by unfold u;split <;>omega
  have h := even n le_rfl u y ux.1 ux.2 c d (by omega)
  simp only [Nat.sub_self,mul_zero,zero_add,pow_one] at h
  exact (feed u y ux.1 ux.2 c d T le_rfl h).1 (by omega) x (by omega)

/-- At a forced rare bond both endpoints are already known. An unforced
step continues a fresh cluster. No independence is assumed of old locks. -/
theorem reached {s : Rotor} {f r : Tiles} {A : Set Cell} {j : ℕ}
    (start : corner s home ∈ A)
    (pins : ∀ i < j, let p := follow f home i
                    f p.1 = s → r p.1 ≠ s → corner s (next f p) ∈ A) :
    ∃ a ∈ A, Joined s r a (corner s (follow f home j)) := by
  induction j with
  | zero => exact ⟨_,start,.here⟩
  | succ j ih =>
    obtain ⟨a,h,k⟩ := ih fun i hi => pins i (by omega)
    rw [follow]
    rcases tile s f _ (proper_follow f j) with eq | ⟨t,b⟩
    · rw [eq];exact ⟨_,h,k⟩
    by_cases e : r (follow f home j).1 = s
    · exact ⟨_,h,.step k e b⟩
    · exact ⟨_,pins j (by omega) t e,.here⟩

end
end TurmiteLean.Redraw.Probability.Bias

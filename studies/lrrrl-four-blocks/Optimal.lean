import Primal
import Bounds
namespace Four
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem major (l : Pool) (f : Trace → Int) (x : Int)
    (h : ∀ a ∈ l, f a.2 ≤ x) : weighted l f ≤ (mass l : Int) * x := by
  induction l with
  | nil => simp [weighted,mass]
  | cons a l ih =>
    specialize ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have k := Int.mul_le_mul_of_nonneg_left (h a (by simp)) (Int.natCast_nonneg a.1)
    simp only [weighted,mass,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul] at ih ⊢
    exact Int.add_le_add k ih

def expectation (w : Weights) (s : Nat) := weighted (pool s) (value w s)
theorem capMean {w u} (hc : Caps w u) (s : Nat) (hs : s < 8) :
    expectation w s ≤ 137952 * u s := by
  obtain ⟨v,m⟩ := verified s hs
  have hh : ∀ a ∈ pool s, value w s a.2 ≤ u s := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hc s hs _ (sound (List.all_eq_true.mp v b hb))
  have := major _ _ _ hh
  rw [m] at this
  exact this

theorem linear (l : Pool) (s : Nat) (z : Place × Int) (w : Weights) :
    weighted l (value (z::w) s) =
      z.2 * weighted l (fun h => arrivals s h z.1) + weighted l (value w s) := by
  induction l with
  | nil => simp [weighted]
  | cons a l ih =>
    change (a.1 : Int) * (z.2 * arrivals s a.2 z.1 + value w s a.2) +
      weighted l (value (z::w) s) = z.2 * ((a.1 : Int) * arrivals s a.2 z.1 +
      weighted l (fun h => arrivals s h z.1)) + ((a.1 : Int) * value w s a.2 + weighted l (value w s))
    rw [ih,Int.mul_add,Int.mul_left_comm (a.1 : Int) z.2,Int.mul_add z.2]
    omega

theorem step (z : Place × Int) (w : Weights) :
    total (expectation (z::w)) =
    z.2 * total (fun s => avg s z.1) + total (expectation w) := by
  simp only [total,expectation,linear,avg,Int.mul_add]
  omega

theorem signed (x d : Int) (h : -792 ≤ d ∧ d ≤ 792) : x*d ≤ 792 * (x.natAbs : Int) := by
  by_cases a : 0 ≤ x
  · have := Int.mul_le_mul_of_nonneg_left h.2 a
    omega
  · have := Int.mul_le_mul_of_nonneg_left h.1 (show 0 ≤ -x by omega)
    simp only [Int.neg_mul] at this
    omega

theorem discrepancy (w : Weights) (ok : Allowed w) :
    137952*demand w - total (expectation w) ≤ 792*norm w := by
  induction w with
  | nil =>
    have e (l : Pool) (s : Nat) : weighted l (value [] s) = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih => simpa [weighted,value,dot] using ih
    simp [demand,total,expectation,e,norm]
  | cons z w ih =>
    specialize ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    have b := signed z.2 _ (residual z.1 (ok z (by simp)))
    unfold delta at b
    rw [Int.mul_sub,Int.mul_comm z.2 137952] at b
    rw [step]
    simp only [demand,norm,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

theorem optimal {w u} (ok : Allowed w) (hc : Caps w u) :
    1916*(demand w - total u) ≤ 11*norm w := by
  have a := discrepancy w ok
  have b : total (expectation w) ≤ 137952 * total u := by
    simp only [total,Int.mul_add]
    have h := capMean hc
    exact Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add
      (Int.add_le_add (Int.add_le_add (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide)))
      (h 3 (by decide))) (h 4 (by decide))) (h 5 (by decide))) (h 6 (by decide))) (h 7 (by decide))
  omega

theorem sharp : Allowed chosen ∧ Caps chosen cap ∧ norm chosen = 1916 ∧
    demand chosen - total cap = 11 ∧ ∀ u, Caps chosen u → 845 ≤ total u := by
  have := constants
  refine ⟨allowed,supply,this.2.1,by omega,?_⟩
  intro u hu
  have := optimal allowed hu
  omega
#print axioms optimal
#print axioms sharp
end Four

import Exposed
/-! A local account on any adjacent pair of input ports. No resets. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Memory Short MillerMirror

def cost (t : ℕ) (z : P) := value ((Memory.walk LLRRL blank t).symbols (mirror z))
def need (t : ℕ) (z : P) := max 0 (cost t z)
def give (t : ℕ) (z : P) := min 0 (cost t z)

theorem clock (t : ℕ) (z : P) : pixel t z = 1 + readsOf world t z := by
  induction t with
  | zero => change 1 = 1 + _; simp [readsOf]
  | succ t ih =>
    rw [tick,ih]
    unfold readsOf
    rw [Finset.range_add_one, Finset.filter_insert]
    have ne : t ∉ (Finset.range t).filter (fun i => point i = z) := by simp
    by_cases h : point t = z
    · rw [ite_eq_left h.symm,ite_eq_left h,Finset.card_insert_of_notMem ne,Nat.add_assoc]
    · rw [ite_eq_right (Ne.symm h),ite_eq_right h,add_zero]

theorem price (t : ℕ) (z : P) : cost t z = 2 - (weight (pixel t z) : ℤ) := by
  have u := site_clock world t z
  have init : weight (world.v z) = 2 := rfl
  rw [init] at u
  unfold cost
  rw [value_eq]
  change 5 * (turnsOf world t z : ℤ) - 2 * (readsOf world t z : ℤ) =
    2 - (weight ((Window.walk world t).v z) : ℤ)
  omega

theorem bound (t : ℕ) (z : P) : need t z ≤ 2 := by
  unfold need
  rw [price];omega

theorem untouched {t : ℕ} {z : P} (b : Blank z t) : pixel t z = 1 := by
  rw [clock]
  have k : readsOf world t z = 0 := by
    unfold readsOf
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun i hi => b _ (Finset.mem_range.mp hi)
  rw [k,add_zero]

theorem quiet {z : P} {t : ℕ} (q : Quiet z t) : pixel t z ≤ 3 := by
  induction t with
  | zero => exact show 1 ≤ 3 by decide
  | succ t ih =>
    have f := ih (fun i l => q i (by omega))
    rw [tick]
    split
    · next e =>
      have := Nat.lt_of_not_ge (fun k => q t (by omega) e.symm ((phase_at e.symm).mpr k))
      omega
    · omega

theorem paid {z : P} {t : ℕ} (h : pixel t z ≤ 4) : need t z = 0 := by
  have k := clock t z
  have lo : 1 ≤ pixel t z := by omega
  unfold need
  rw [price]
  generalize pixel t z = n at lo h ⊢
  interval_cases n <;> decide

theorem funds {z : P} {t : ℕ} (q : Quiet z t) (b : ¬Blank z t) : give t z ≤ -2 := by
  have h := quiet q
  unfold Blank at b
  push Not at b
  obtain ⟨i,l,e⟩ := b
  have a := mono z (show i+1 ≤ t by omega)
  rw [tick,ite_eq_left e.symm] at a
  have := clock i z
  have lo : 2 ≤ pixel t z := by omega
  unfold give
  rw [price]
  generalize pixel t z = n at lo h ⊢
  interval_cases n <;> decide

namespace Frame
variable {g : Frame} {T : ℕ}

def due (g : Frame) (t : ℕ) := need t g.a + need t g.b + give t g.c + give t g.e

theorem due_le (g : Frame) (t : ℕ) : g.due t ≤ 4 := by
  have := bound t g.a
  have := bound t g.b
  unfold due give
  omega

theorem paired (off : Off g.f T) (c : Quiet g.c T) (d : Quiet g.e T)
    (h : 0 < g.due T) : g.Twin T := by
  have thin : Blank g.c T ∨ Blank g.e T := by
    by_contra! z
    have := funds c z.1
    have := funds d z.2
    have := bound T g.a
    have := bound T g.b
    unfold due at h
    omega
  have u : g.Exposed T := ⟨off,c,d,thin⟩
  rcases classify u with a|b
  · have i : pixel T g.a ≤ 4 ∧ pixel T g.b ≤ 4 := by
      unfold Stage at a;rcases a with z|z <;> omega
    unfold due give at h
    rw [paid i.1,paid i.2] at h
    omega
  · exact b

theorem between {z : P} {i j : ℕ} (hit : point i = z)
    (h : pixel j z = pixel i z + 1) {k : ℕ} (l : i < k) (u : k < j) : point k ≠ z := by
  intro v
  have a := mono z (show i+1 ≤ k by omega)
  have b := mono z (show k+1 ≤ j by omega)
  rw [tick,ite_eq_left hit.symm] at a
  rw [tick,ite_eq_left v.symm] at b
  omega

theorem isolated {i j : ℕ} (a : g.Pass 3 i) (b : g.Pass 4 j)
    {k : ℕ} (l : i+1 < k) (u : k < j) : point k ≠ g.a ∧ point k ≠ g.b := by
  exact ⟨between a.atA (j:=j) (by rw [a.oldA,b.oldA]) (by omega) u,
    between (show point (i+1) = g.b from at_port a.onB)
      (j:=j+1) (by rw [a.oldB,b.oldB]) l (by omega)⟩

end Frame
end TurmiteLean.Highways.PhaseOne.Returns

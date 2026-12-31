import Home.Process

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- A horizontal arrival at an odd checkerboard tile produces a
vertical move. Count those lock bits modulo two. -/
def vertical (d : Cell × Rotor) : Prop := (d.1.1+d.1.2)%2 = 1
def number (x : Mask) := (x.filter vertical).card

theorem toggle (x : Mask) (d : Cell × Rotor) :
    (number (x ∆ {d}) : ℤ)%2 =
    ((number x : ℤ) + if vertical d then 1 else 0)%2 := by
  by_cases h : vertical d
  · by_cases e : d ∈ x
    · have z : (x ∆ {d}).filter vertical = (x.filter vertical).erase d := by
        ext c
        by_cases a : c = d <;> simp [Finset.mem_symmDiff,a,e]
      have m : d ∈ x.filter vertical := Finset.mem_filter.mpr ⟨e,h⟩
      have p := Finset.card_pos.mpr (show (x.filter vertical).Nonempty from ⟨d,m⟩)
      unfold number
      rw [z, Finset.card_erase_of_mem m, ite_eq_left h]
      omega
    · have z : (x ∆ {d}).filter vertical = insert d (x.filter vertical) := by
        ext c
        by_cases a : c = d <;> simp [Finset.mem_symmDiff,a,e,h]
      unfold number
      rw [z,Finset.card_insert_of_notMem (by simp [e]),ite_eq_left h]
      simp
  · have z : (x ∆ {d}).filter vertical = x.filter vertical := by
      ext c
      by_cases a : c = d <;> simp [Finset.mem_symmDiff,a,h]
    simp [number,z,h]

theorem parity_walk {r : Tiles} {p : Position} {z : Mask}
    (A : Walk r p z) (ok : Proper p) (bd : -1 ≤ p.1.2) :
    ((number z : ℤ) + p.1.2)%2 = 1 := by
  induction A with
  | stop h =>
    have := show number ∅ = 0 by simp [number]
    omega
  | @step p z h a ih =>
    have hh : -1 ≤ (next r p).1.2 := by
      simp only [next]
      generalize Parity.turn _ _ = b
      cases b <;> simp [neighbour] <;> omega
    have k := ih (proper_next r ok) hh
    have e := toggle z (p.1,r p.1)
    obtain ⟨⟨i,j⟩,s⟩ := p
    simp only [Proper] at ok
    cases s <;> cases w : r (i,j) <;>
      simp [w,next,vertical,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour] at ok e k ⊢ <;>
      split_ifs at e <;> omega

theorem no_hold (v : Word) (x : Mask) : kernel v x x = 0 ∨ weight v x = 0 := by
  by_cases e : weight v x = 0
  · exact .inr e
  left
  have eq : event x x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro f a
    have b : Walk f home ∅ := by
      rw [← show x ∆ x = (∅ : Mask) by ext;simp]
      exact a.2
    have := parity_walk b proper_home (by simp [home])
    simp [home,number] at this
  simp [kernel,e,eq]

theorem no_first (v : Word) : kernel v ∅ ∅ = 0 :=
  (no_hold v ∅).resolve_right (by rw [weight_free];simp)

theorem parity_sum (x y : Mask) :
    (number (x ∆ y) : ℤ)%2 = ((number x : ℤ) + number y)%2 := by
  induction y using Finset.induction_on with
  | empty => rw [show x ∆ (∅ : Mask) = x by ext a;simp [Finset.mem_symmDiff],show number ∅ = 0 by simp [number]];simp
  | @insert d y h ih =>
    have e : insert d y = y ∆ {d} := by
      ext a
      by_cases b : a = d <;> simp [Finset.mem_symmDiff,h,b]
    rw [e,← symmDiff_assoc]
    have a := toggle y d
    have b := toggle (x ∆ y) d
    omega

variable {v : Word}

theorem odd_change {x y : Mask} (hx : weight v x ≠ 0) (p : kernel v x y ≠ 0) :
    weight v y ≠ 0 ∧ (number y : ℤ)%2 = ((number x : ℤ)+1)%2 := by
  have h : weight v x * kernel v x y ≠ 0 := mul_ne_zero hx p
  constructor
  · intro e
    rw [balance,e,zero_mul] at h
    contradiction
  · rw [flux] at h
    obtain ⟨f,hf⟩ := nonempty_of_measure_ne_zero h
    have a := parity_walk (show Walk f home (x ∆ y) from hf.2) proper_home (by simp [home])
    simp only [home,add_zero] at a
    have b := parity_sum x y
    omega

def atLap (w : Stream) : ℕ → Mask
  | 0 => ∅
  | n+1 => w n (atLap w n)

theorem resets_even (V : Both v) :
    ∀ᵐ w ∂law V, ∀ n, atLap w n = ∅ → n % 2 = 0 := by
  have a : ∀ᵐ w ∂law V, ∀ (n : ℕ) (x y : Mask), w n x = y → kernel v x y ≠ 0 := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
    by_cases p : kernel v x y = 0
    · have e := congrArg (fun μ : Measure Menu => μ (first x y))
        (Measure.infinitePi_map_eval (fun _ : ℕ => menu V) n)
      rw [Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => Menu) n) (first_meas x y),first_prob,p] at e
      rw [ae_iff]
      simp only [p,ne_eq,not_true_eq_false,imp_false,not_not]
      exact e
    · exact Eventually.of_forall fun _ _ => p
  filter_upwards [a] with w hw
  have b (n : ℕ) : weight v (atLap w n) ≠ 0 ∧
      (number (atLap w n) : ℤ)%2 = (n : ℤ)%2 := by
    induction n with
    | zero => simp [atLap,number,weight_free]
    | succ n ih =>
      rw [atLap]
      have g := odd_change ih.1 (hw n _ _ rfl)
      exact ⟨g.1,by omega⟩
  intro n h
  have z := (b n).2
  rw [h, show number ∅ = 0 by simp [number]] at z
  omega

end
end TurmiteLean.Redraw.Probability.Home

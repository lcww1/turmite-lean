import Accounts
/-!
A geometric obstruction with two possible histories. It is proved for
all prefixes, including stops on an unfinished visit to the exterior.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window
open scoped Classical

def dueColour (t : ℕ) (z : P) := pixel t z % 5 = 0
def weakColour (t : ℕ) (z : P) := pixel t z % 5 ≠ 2 ∧ pixel t z % 5 ≠ 3

/-- Literal colour four on at least one input, with at least one
outward port outside the literal credit colours one and two. -/
def Shape (g : Frame) (t : ℕ) :=
    (dueColour t g.a ∨ dueColour t g.b) ∧ (weakColour t g.c ∨ weakColour t g.e)

def Opened (g : Frame) (t : ℕ) :=
    ∃ i < t, (point i = g.c ∨ point i = g.e) ∧ switch i

/-- The test counts distinct faces, never passages with multiplicity. -/
def Candidate (g : Frame) (t : ℕ) := Shape g t ∧ (Opened g t ∨ g.Twin t)

noncomputable def pressure (d t : ℕ) :=
    ((faces d t).filter (fun g => Candidate g t)).card

theorem prices (t : ℕ) (z : P) :
    (¬ dueColour t z → need t z = 0) ∧ (¬ weakColour t z → give t z ≤ -2) := by
  unfold dueColour weakColour need give
  rw [price]
  unfold weight Ant.pot
  have h := Nat.mod_lt (pixel t z) (by decide : 0 < 5)
  generalize pixel t z % 5 = k at h ⊢
  interval_cases k <;> decide

theorem shape {g : Frame} {t : ℕ} (bad : 0 < g.due t) : Shape g t := by
  unfold Frame.due at bad
  constructor
  · by_contra! k
    rw [(prices _ _).1 k.1,(prices _ _).1 k.2] at bad
    unfold give at bad;omega
  · by_contra! k
    have := (prices _ _).2 k.1
    have := (prices _ _).2 k.2
    have := bound t g.a
    have := bound t g.b
    omega

theorem alternatives {g : Frame} {t : ℕ} (off : Off g.f t) (bad : 0 < g.due t) :
    Candidate g t := by
  refine ⟨shape bad,?_⟩
  by_cases k : Opened g t
  · exact .inl k
  · exact .inr (Frame.paired off
       (fun i l v s => k ⟨i,l,.inl v,s⟩) (fun i l v s => k ⟨i,l,.inr v,s⟩) bad)

theorem one_active (d t : ℕ) :
    ((faces d t).filter (fun g => faceOf (w t) = g.f)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro g m l n
  obtain ⟨a,u⟩ := Finset.mem_filter.mp m
  obtain ⟨b,v⟩ := Finset.mem_filter.mp n
  exact faithful (aligned_at a).1 (aligned_at b).1 (u.symm.trans v)

theorem count_bound (d t : ℕ) :
    snapshot d t ≤ 4 * (pressure d t : ℤ) + 4 := by
  have u := one_active d t
  refine (balance d t).trans ?_
  calc
    _ ≤ ∑ g ∈ faces d t, ((if Candidate g t then (4:ℤ) else 0) +
         (if faceOf (w t) = g.f then (4:ℤ) else 0)) := by
      apply Finset.sum_le_sum
      intro g _
      have a := g.due_le t
      split_ifs with c o o <;> try omega
      exact le_of_not_gt (fun p => c (alternatives o p))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
      unfold pressure
      simp only [Finset.sum_const,nsmul_eq_mul]
      omega

theorem count_size (d t : ℕ) : pressure d t ≤ area t := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (area_bound t)

end TurmiteLean.Highways.PhaseOne.Returns

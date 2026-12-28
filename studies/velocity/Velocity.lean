import Velocity.Limits

/-!
# Velocity of a literal ant on the square lattice

The position-only Highway predicate is exactly the one from Memory.
The repeat certificate additionally gives heading and old-read repetition.
The proof follows Tim McNamara, Linear escape forces a highway, §§1–2.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory Filter Asymptotics Topology

variable {w : Word} {s : State}

theorem speed_pos {p : ℕ} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0)) :
    0 < (size v:ℝ)/p := by
  have a : 0 < size v := by
    unfold size
    by_contra h
    exact hv (Prod.ext (by change v.1=0;omega) (by change v.2=0;omega))
  exact div_pos (by exact_mod_cast a) (by exact_mod_cast hp)

theorem vector_ne {p : ℕ} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0)) :
    vector v p ≠ (0,0) := by
  have pp : (p:ℝ) ≠ 0 := by positivity
  intro eq
  simp only [vector,Prod.mk.injEq,div_eq_zero_iff,pp,or_false,Int.cast_eq_zero] at eq
  exact hv (Prod.ext eq.1 eq.2)

/-- Sublinear running maximum rules out even positional translation.
This implication does not need the finite seed hypotheses. -/
theorem excludes (h : Sublinear w s) : ¬ Highway w s := by
  rintro ⟨A,p,v,hp,hv,tr⟩
  have eq := tendsto_nhds_unique (highway_limits hp tr).2 (sublinear_rate h)
  exact (speed_pos hp hv).ne' eq

theorem sublinear_iff (valid : Valid w s) (paint : Painted s) :
    Sublinear w s ↔ ¬ Highway w s :=
  ⟨excludes,fun h => sublinear_of_no_tail valid paint
    (fun ex => by obtain ⟨_,t⟩ := ex; exact h t.highway)⟩

theorem highway_iff_tail (valid : Valid w s) (paint : Painted s) :
    Highway w s ↔ ∃ e, Tail w s e := by
  constructor
  · intro h
    by_contra no
    exact excludes (sublinear_of_no_tail valid paint no) h
  · rintro ⟨_,t⟩
    exact t.highway

/-- A nonzero average displacement is equivalent to a highway. -/
theorem zero_iff (valid : Valid w s) (paint : Painted s) :
    Tendsto (average w s) atTop (𝓝 (0,0)) ↔ ¬ Highway w s := by
  refine ⟨?_,fun no => sublinear_velocity ((sublinear_iff valid paint).mpr no)⟩
  rintro h ⟨A,p,v,hp,hv,tr⟩
  exact vector_ne hp hv (tendsto_nhds_unique (highway_limits hp tr).1 h)

/-- The speed of the running maximum converges, and a single positive
threshold reached arbitrarily late already forces periodic translation. -/
theorem fast_iff (valid : Valid w s) (paint : Painted s) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in atTop, ε ≤ rate w s t) ↔ Highway w s := by
  constructor
  · rintro ⟨ε,hε,freq⟩
    by_contra no
    have slow := sublinear_rate ((sublinear_iff valid paint).mpr no)
    exact freq (slow.eventually (gt_mem_nhds hε) |>.mono fun _ h => not_le.mpr h)
  · rintro ⟨A,p,v,hp,hv,tr⟩
    have h := speed_pos hp hv
    obtain ⟨ε,hε,hv'⟩ := exists_between h
    refine ⟨ε,hε,Eventually.frequently ?_⟩
    exact ((highway_limits hp tr).2.eventually (lt_mem_nhds hv')).mono fun _ a => le_of_lt a

/-- Simultaneous velocity and radius limits with a common positive
denominator. The zero case uses v = (0,0) and p = 1. -/
theorem velocity (valid : Valid w s) (paint : Painted s) :
    ∃ (v : Cell) (p : ℕ), 0 < p ∧
      Tendsto (average w s) atTop (𝓝 (vector v p)) ∧
      Tendsto (rate w s) atTop (𝓝 ((size v:ℝ)/p)) ∧
      (v ≠ (0,0) ↔ Highway w s) ∧
      (v ≠ (0,0) → ∃ A, Repeats w s A p v) := by
  by_cases h : Highway w s
  · obtain ⟨e,A,p,v,hp,hv,rep⟩ := (highway_iff_tail valid paint).mp h
    have ne : v ≠ (0,0) := by intro eq;subst v;cases e <;> simp [coord] at hv
    have lim := highway_limits hp rep.translates
    exact ⟨v,p,hp,lim.1,lim.2,⟨fun _ => h,fun _ => ne⟩,fun _ => ⟨A,rep⟩⟩
  · have u := (sublinear_iff valid paint).mpr h
    refine ⟨(0,0),1,by decide,?_,?_,by simp [h],by simp⟩
    · simpa [vector] using sublinear_velocity u
    · simpa [size] using sublinear_rate u

theorem rational_velocity (valid : Valid w s) (paint : Painted s) :
    ∃ x y : ℚ, Tendsto (average w s) atTop (𝓝 ((x:ℝ),(y:ℝ))) ∧
      ((x,y) ≠ (0,0) ↔ Highway w s) := by
  obtain ⟨v,p,hp,lim,_,iff,_⟩ := velocity valid paint
  refine ⟨(v.1:ℚ)/p,(v.2:ℚ)/p,?_,?_⟩
  · simpa [vector] using lim
  · have pp : (p:ℚ) ≠ 0 := by positivity
    rw [← iff]
    simp [Prod.ext_iff,div_eq_zero_iff,pp]

theorem blank_iff (w : Word) : Sublinear w blank ↔ ¬ Highway w blank :=
  sublinear_iff (valid_blank w) paint_blank

end TurmiteLean.Highways.Velocity

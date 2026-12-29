import DepthBudget
/-! A six-against-five obstruction for the global assignment at exact depth. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset
open scoped Classical

def possible : Finset ℕ := {12,21,22,24,25}

theorem data288 :
    6 ≤ ((thirds 1 288).image outer).card ∧
    entries 0 82 = 11 ∧ entries 0 288 = 26 ∧
    (∀ z ∈ thirds 1 288, pixel 82 z ≤ 1) := by
  decide +kernel

theorem depths288 :
    ∀ i ∈ range 289, 11 < entries 0 i → entries 0 i < 26 →
      1 < row i → entries 0 i ∈ possible := by
  decide +kernel

theorem six : 6 ≤ (leaders 1 288).card := by
  have e : (thirds 1 288).image outer = ((thirds 1 288).image owner).image Frame.f := by
    rw [image_image]; rfl
  have u := data288.1
  rw [e] at u
  have g := u.trans card_image_le
  rw [← cover_leaders,card_image_of_injOn (one_leader _ _)] at g
  exact g

def includeOuter {d t : ℕ} (z : ↥(leaders d t)) : ↥(leaders 0 t) :=
  ⟨z.val,from_outer z.property⟩

theorem includeOuter_inj {d t : ℕ} : Function.Injective (includeOuter (d:=d) (t:=t)) :=
  fun _ _ e => Subtype.ext (congrArg (fun v : ↥(leaders 0 t) => v.val) e)

theorem overload {t : ℕ} (a : 6 ≤ (leaders 1 t).card)
    (b : entries 0 82 = 11) (c : entries 0 t = 26)
    (l : ∀ z ∈ thirds 1 t, pixel 82 z ≤ 1)
    (e : ∀ i ∈ range (t+1), 11 < entries 0 i → entries 0 i < 26 →
      1 < row i → entries 0 i ∈ possible) : ¬ Plan 0 1 t := by
  rintro ⟨f,inj,ok⟩
  let Z := ↥(leaders 1 t)
  let up : Z → ↥(leaders 0 t) := includeOuter
  let g := fun z : Z => entries 0 (f (up z)).1
  have distinct : Function.Injective g := by
    intro z y h
    have a := (ok (up z)).2
    have b := (ok (up y)).2
    have ab : (f (up z)).2 = (f (up y)).2 := by omega
    have ez : entries 0 (f (up z)).1 = entries 0 (f (up y)).1 := h
    have e : up z = up y := inj (Prod.ext ez ab)
    exact includeOuter_inj (d:=1) (t:=t) e
  have sub : univ.image g ⊆ possible := by
    intro i a
    obtain ⟨z,_,rfl⟩ := mem_image.mp a
    have w := (mem_filter.mp z.property).1
    have jj := (mem_filter.mp w).2
    have j := (mem_filter.mp (mem_filter.mp w).1).2
    have m := l z.val w
    have d : 82 ≤ whenRead z.val 1 := by
      by_contra! b
      exact (not_lt_of_ge m) ((read_spec (n:=1) (t:=t) (z:=z.val)
        (by omega)).2.1.trans_le (mono z.val b.le))
    obtain ⟨⟨_,k,x,y⟩,_⟩ := ok (up z)
    change shell z.val ≤ _ at k
    have v : 11 < g z := lt_of_eq_of_lt b.symm ((rising 0 d).trans_lt x)
    have u : g z < 26 := lt_of_lt_of_eq (y.trans_le (dates (up z)).2.2) c
    have et : (f (up z)).1 < t+1 := by
      by_contra! ge
      have h := rising 0 (show t ≤ (f (up z)).1 by omega)
      rw [c] at h
      exact (not_le_of_gt u) h
    exact e _ (mem_range.mpr et) v u (by omega)
  have b := card_le_card sub
  have p : possible.card = 5 := by decide
  rw [card_image_of_injective _ distinct,card_univ,p] at b
  have u : 6 ≤ Fintype.card Z := by simpa [Z] using a
  omega

theorem obstruction : ¬ Plan 0 1 288 :=
  overload six data288.2.1 data288.2.2.1 data288.2.2.2 depths288

theorem no_exact {t : ℕ} (ht : 288 ≤ t) : ¬ Plan 0 1 t :=
  fun h => obstruction (earlier h ht)

end TurmiteLean.Highways.PhaseOne.Returns.Home

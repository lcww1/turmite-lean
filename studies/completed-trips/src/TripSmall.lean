import TripStrict
/-! Kernel-checked sharp example. At move 114 eight far faces have a
representative at the home boundary. A complete intervening trip exists
for each, but insisting that it start after read two already fails. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Finset
open scoped Classical

-- The signs are in the reflected coordinates.
def place (f : P) : ℕ :=
  if f = (-2,-2) then 2 else if f = (0,-2) then 3 else if f = (2,-2) then 4
  else if f = (-2,0) then 5 else if f = (2,0) then 6 else if f = (2,2) then 7
  else if f = (0,2) then 8 else 9

def earlyDate (n : ℕ) : ℕ := if n=2 then 13 else if n≤4 then 18 else 28
def lateDate (n : ℕ) : ℕ := if n≤8 then 73 else 82

theorem data114 :
    ((thirds 0 114).image outer).card = 8 ∧ entries 0 41 = 5 ∧ entries 0 114 = 11 ∧
    (∀ z ∈ thirds 0 114, pixel 40 z ≤ 2 ∧
       (let n := place (outer z)
        1 < pixel (earlyDate n) z ∧ entries 0 (earlyDate n) < n ∧
        pixel (lateDate n) z ≤ 3 ∧ n < entries 0 (lateDate n))) ∧
    (∀ z ∈ thirds 0 114, ∀ u ∈ thirds 0 114, place (outer z) = place (outer u) → outer z = outer u) := by
  decide +kernel

theorem eight114 : (leaders 0 114).card = 8 := by
  have e : (thirds 0 114).image outer = ((thirds 0 114).image owner).image Frame.f := by
    rw [image_image]; rfl
  have b : Set.InjOn Frame.f ↑((thirds 0 114).image owner) := by
    intro g hg l hl p
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    obtain ⟨y,_,rfl⟩ := mem_image.mp hl
    exact faithful (aligned _) (aligned _) p
  have u := data114.1
  rw [e,card_image_of_injOn b,← cover_leaders,card_image_of_injOn (one_leader _ _)] at u
  exact u

theorem returned114 : Returned 0 114 := by
  refine ⟨fun z => place (outer z.val),?_,?_⟩
  · intro z u e
    have p := data114.2.2.2.2 _ (mem_filter.mp z.property).1 _ (mem_filter.mp u.property).1 e
    exact Subtype.ext (one_leader _ _ z.property u.property (faithful (aligned _) (aligned _) p))
  · intro z
    have v := (mem_filter.mp z.property).1
    obtain ⟨_,a,b,c,f⟩ := data114.2.2.2.1 _ v
    have hi := (read_spec (mem_filter.mp v).2).2.1
    have u : lateDate (place (outer z.val)) ≤ whenRead z.val 3 := by
      by_contra! h
      exact (not_lt_of_ge c) (hi.trans_le (mono z.val h.le))
    exact ⟨(rising 0 (read_spec a).1).trans_lt b,f.trans_le (rising 0 u)⟩

def Delayed (d t : ℕ) :=
    ∃ f : ↥(leaders d t) → ℕ, Function.Injective f ∧
      ∀ z, entries d (whenRead z.val 2) < f z ∧ f z < endTrip d t z

theorem not_delayed114 : ¬ Delayed 0 114 := by
  rintro ⟨f,i,p⟩
  have sub : univ.image f ⊆ Icc 6 10 := by
    intro a h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    have m := (mem_filter.mp z.property).1
    have k := (data114.2.2.2.1 _ m).1
    have b := (mem_filter.mp m).2
    have c := (read_spec (n:=2) (t:=114) (z:=z.val) (by omega)).2.1
    have l : 41 ≤ whenRead z.val 2 := by
      by_contra! q
      have := mono z.val (show whenRead z.val 2 ≤ 40 by omega);omega
    have v := rising 0 l
    have g := (dates z).2.2
    have := p z
    rw [data114.2.1] at v
    rw [data114.2.2.1] at g
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have u := card_le_card sub
  simp [card_image_of_injective _ i,eight114,Nat.card_Icc] at u
end TurmiteLean.Highways.PhaseOne.Returns

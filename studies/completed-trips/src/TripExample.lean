import TripSpare
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
namespace TurmiteLean.Highways.PhaseOne.Returns
theorem exampleEntries : entries 0 332 = 26 := by decide +kernel
theorem exampleSites : (fourth 0 332).card = 27 := by decide +kernel

theorem no_one : ¬ Allocated 1 0 332 := by
  intro h
  have z := slots_used ((block_test _ _ _).mp h)
  rw [exampleEntries,exampleSites] at z
  omega

open Ant Window Finset
def spots : Finset P :=
    {(-2,-1),(-2,-2),(-1,-2),(0,-2),(1,-2),(2,-2),(3,-2),(3,-1),
     (3,2),(3,3),(2,3),(1,3),(0,3)}

def trips : Finset ℕ := {11,24,25,26}

theorem counts332 :
    spots.card = 13 ∧ trips.card = 4 ∧
    entries 0 88 = 11 ∧ entries 0 112 = 11 ∧
    entries 0 232 = 24 ∧ entries 0 256 = 25 ∧ entries 0 263 = 26 := by
  decide +kernel

theorem visits332 : ∀ z ∈ spots,
    z ∈ fourth 0 332 ∧ pixel 87 z = 1 ∧ pixel 112 z = 2 ∧
      pixel 231 z = 2 ∧ pixel 256 z = 3 ∧ pixel 262 z = 3 := by
  decide +kernel

theorem confinement {z : P} (f : z ∈ spots) {k : ℕ} (u : Contacts 0 z k) :
    k ∈ trips := by
  obtain ⟨n,l,r,rfl⟩ := u
  obtain ⟨m,a,b,c,e,f⟩ := visits332 z f
  obtain ⟨_,_,v,w,p,q,s⟩ := counts332
  have j := exampleEntries
  have high : 4 < pixel 332 z := (mem_filter.mp m).2
  obtain ⟨stop,h,_⟩ := read_spec (n:=n) (show n < pixel 332 z by omega)
  simp [trips]
  by_cases g : n=1
  · have lo : 88 ≤ whenRead z n := by
      by_contra! bad
      have := mono z (show whenRead z n ≤ 87 by omega);omega
    have hi := (read_spec (n:=n) (show n < pixel 112 z by omega)).1
    have := rising 0 lo; have := rising 0 hi;omega
  by_cases t : n=2
  · have lo : 232 ≤ whenRead z n := by
      by_contra! bad
      have := mono z (show whenRead z n ≤ 231 by omega);omega
    have hi := (read_spec (n:=n) (show n < pixel 256 z by omega)).1
    have := rising 0 lo;have := rising 0 hi;omega
  have lo : 263 ≤ whenRead z n := by
    by_contra! bad
    have := mono z (show whenRead z n ≤ 262 by omega);omega
  have := rising 0 lo;have := rising 0 stop;omega

theorem no_three : ¬ Direct 3 0 332 := by
  intro h
  obtain ⟨f,inj,g⟩ := h
  let lift : ↥spots → ↥(fourth 0 332) := fun z => ⟨z.val,(visits332 z.val z.property).1⟩
  have il : Function.Injective lift := by
    intro x y h
    have k := congrArg (fun z : ↥(fourth 0 332) => z.val) h
    exact Subtype.ext k
  have sub : univ.image (f ∘ lift) ⊆ trips ×ˢ range 3 := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b⟩ := g (lift x)
    exact mem_product.mpr ⟨confinement x.property a,mem_range.mpr b⟩
  have k := card_le_card sub
  rw [card_image_of_injective _ (inj.comp il),card_product,card_range,
      counts332.2.1,card_univ,Fintype.card_coe,counts332.1] at k
  omega

end TurmiteLean.Highways.PhaseOne.Returns

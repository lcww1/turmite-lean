import BandSchedule
/-! Both two-height variants fail from the actual blank start. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
open Ant Window Finset
open scoped Classical

def visibleBand (w d t : ℕ) :=
  (((box (d+w+1)).filter fun z => d+1 < shell z ∧ 3 < atSite (run t).b z).image outer).card

theorem real_band (w d t : ℕ) : (activations w d t).card = visibleBand w d t := by
  have u : Set.InjOn outer ↑(activations w d t) := by
    intro z h y k e
    exact one_leader 0 t (in_band.mp h).1 (in_band.mp k).1
      (faithful (aligned _) (aligned _) e)
  rw [← card_image_of_injOn u]
  unfold visibleBand
  have eq (z : P) : atSite (run t).b z = pixel t z := by unfold pixel;rw [literal];rfl
  simp only [eq]
  apply congrArg Finset.card
  apply Subset.antisymm
  · exact image_mono _ fun z h => by
      obtain ⟨m,a,b⟩ := in_band.mp h
      exact mem_filter.mpr ⟨(box_iff z _).mpr b,a,(mem_filter.mp (mem_filter.mp m).1).2⟩
  · intro j m
    obtain ⟨z,n,rfl⟩ := mem_image.mp m
    obtain ⟨f,b,x⟩ := mem_filter.mp n
    obtain ⟨i,q,o,_⟩ := read_site (by decide) x
    have := (read_spec x).1
    have k : z ∈ thirds 0 t := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),o⟩,by omega⟩,x⟩
    have e : owner z ∈ (leaders 0 t).image owner := by
      rw [cover_leaders];exact mem_image_of_mem owner k
    obtain ⟨y,g,r⟩ := mem_image.mp e
    have same : shell y = shell z := by rw [← owner_eq y,r,owner_eq]
    have o' : outer y = outer z := congrArg Frame.f r
    have := (box_iff _ _).mp f
    exact mem_image.mpr ⟨y,in_band.mpr ⟨g,by omega,by omega⟩,o'⟩

def supplied (d t : ℕ) :=
  ((range (t+1)).filter fun i => d < height i ∧ starts i < starts t).image starts

theorem supplied_eq (d t : ℕ) : reached d t = supplied d t := by
  unfold reached
  rw [funext starts_eq,funext height_eq];rfl

theorem real_trips (w d t : ℕ) :
    (trips w d t).card = (supplied d t).card - (supplied (d+w) t).card := by
  rw [← supplied_eq, ← supplied_eq]
  have := split_supply w d t
  omega

end TurmiteLean.Highways.PhaseOne.Returns.Home.Fast

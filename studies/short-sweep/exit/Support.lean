import Checkpoint
import Entrance
/-!
# Exact finite support

Count distinct coloured sites and distinguish zero colour from virgin.
-/
namespace TurmiteLean.Highways.Reserve

theorem Panel.unique (b : Panel) : b.cells.Nodup := by
  unfold cells List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ List.nodup_range
    intro i j ne h
    have eq:=congrArg Prod.fst h
    dsimp at eq
    omega
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro i j ne x hx y hy e
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy
    have eq:=congrArg Prod.snd e
    dsimp at eq
    omega

theorem Panel.listed (b : Panel) (P : Cell → Prop) [DecidablePred P] (n : Nat)
    (bound : ∀ z,P z → b.Inside z)
    (count : (b.cells.filter fun z => decide (P z)).length=n) :
    HasSize P n := by
  refine ⟨_,List.Pairwise.filter _ b.unique,count,?_⟩
  intro z
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hz => ⟨b.covers (bound z hz),hz⟩⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem marked : HasSize band.flag 337 :=
  band.frame.listed band.flag _ (fun _ h => h.1) (by decide +kernel)

theorem coloured : HasSize (fun z => seed.symbols z≠0) 117 :=
  band.frame.listed _ _ (fun z hz => by
    have inside:=bounded z hz
    simp only [band,Panel.Inside]
    omega) (by decide +kernel)

theorem recorded : HasSize (fun z => reference.prior z=true) 127 :=
  band.frame.listed _ _ (fun z hz => by
    apply Classical.byContradiction
    intro off
    simp [reference,Zone.expand,Zone.raw,off] at hz) (by decide +kernel)

namespace Early

theorem marked : HasSize field.flag 337 :=
  field.frame.listed field.flag _ (fun _ h => h.1) (by decide +kernel)

theorem coloured : HasSize (fun z => projected.symbols z≠0) 122 :=
  Panel.listed ⟨1705,-13747,24,21⟩ _ _ (fun z hz => by
    have inside:=finite_seed z hz
    simp only [Panel.Inside]
    omega) (by decide +kernel)

theorem recorded : HasSize (fun z => model.prior z=true) 130 :=
  field.frame.listed _ _ (fun z hz => by
    apply Classical.byContradiction
    intro off
    simp [model,Zone.expand,Zone.raw,off] at hz) (by decide +kernel)

end Early
end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.coloured
#print axioms TurmiteLean.Highways.Reserve.recorded
#print axioms TurmiteLean.Highways.Reserve.Early.coloured
#print axioms TurmiteLean.Highways.Reserve.Early.recorded

import TurmiteLean.Highways.SquareAtlas.Data.LRLLLRRRLLLLLLLR
import TurmiteLean.Highways.SquareCircuit.Residues

/-! Chronological order and lifetime ledgers for every physical cell. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRRLLLLLLLR
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem ordered : Ordered plan := by
  refine ⟨by decide +kernel, ?_⟩
  have h : plan.all (fun g => decide (g.atoms.map Atom.tick=List.range g.atoms.length))=true := by decide +kernel
  intro g hg
  apply (List.pairwise_map (f:=Atom.tick) (R:=(· < ·))).mp
  rw [of_decide_eq_true (List.all_eq_true.mp h g hg)]
  exact List.pairwise_lt_range

private theorem window : Window (lanes plan) 6 := by
  have h : (lanes plan).all (fun a => decide (
    -6<(grid a.atom.pose.cell).u ∧ (grid a.atom.pose.cell).u<6 ∧
    -6<(grid a.atom.pose.cell).v ∧ (grid a.atom.pose.cell).v<6))=true := by decide +kernel
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

private theorem residue0 : ∀ j : Fin 4, residueCheck (lanes plan) 6 16 0 j=true := by decide +kernel
private theorem residue1 : ∀ j : Fin 4, residueCheck (lanes plan) 6 16 1 j=true := by decide +kernel
private theorem residue2 : ∀ j : Fin 4, residueCheck (lanes plan) 6 16 2 j=true := by decide +kernel
private theorem residue3 : ∀ j : Fin 4, residueCheck (lanes plan) 6 16 3 j=true := by decide +kernel

theorem ledgers (z : Cell) : Good (book (lanes plan) (grid z)) 16 := by
  apply ledgers_of_residues window
  intro i j
  match i with
  | ⟨0,_⟩ => exact residue0 j
  | ⟨1,_⟩ => exact residue1 j
  | ⟨2,_⟩ => exact residue2 j
  | ⟨3,_⟩ => exact residue3 j

end TurmiteLean.Highways.SquareAtlas.LRLLLRRRLLLLLLLR

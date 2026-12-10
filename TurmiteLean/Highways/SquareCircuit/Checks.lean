import TurmiteLean.Highways.SquareCircuit.Data

/-! Finite ledger and chronological ordering certificates. -/
namespace TurmiteLean.Highways.SquareCircuit.SquareRule

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem sorted : Ordered plan := by
  refine ⟨by decide +kernel, ?_⟩
  have h : plan.all (fun g => decide (g.atoms.Pairwise (fun a b => a.tick<b.tick))) = true := by decide +kernel
  exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

private theorem window : Window (lanes plan) 5 := by
  have h : (lanes plan).all (fun a => decide (
    -5<(grid a.atom.pose.cell).u ∧ (grid a.atom.pose.cell).u<5 ∧
    -5<(grid a.atom.pose.cell).v ∧ (grid a.atom.pose.cell).v<5)) = true := by decide +kernel
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

private theorem row0 : rowCheck (lanes plan) 5 (-5)=true := by decide +kernel
private theorem row1 : rowCheck (lanes plan) 5 (-4)=true := by decide +kernel
private theorem row2 : rowCheck (lanes plan) 5 (-3)=true := by decide +kernel
private theorem row3 : rowCheck (lanes plan) 5 (-2)=true := by decide +kernel
private theorem row4 : rowCheck (lanes plan) 5 (-1)=true := by decide +kernel
private theorem row5 : rowCheck (lanes plan) 5 (0)=true := by decide +kernel
private theorem row6 : rowCheck (lanes plan) 5 (1)=true := by decide +kernel
private theorem row7 : rowCheck (lanes plan) 5 (2)=true := by decide +kernel
private theorem row8 : rowCheck (lanes plan) 5 (3)=true := by decide +kernel
private theorem row9 : rowCheck (lanes plan) 5 (4)=true := by decide +kernel
private theorem row10 : rowCheck (lanes plan) 5 (5)=true := by decide +kernel

theorem ledgers (z : Cell) : Good (book (lanes plan) (grid z)) := by
  apply all_ledgers window
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have hi := List.mem_range.mp hi
  change i<11 at hi
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

end TurmiteLean.Highways.SquareCircuit.SquareRule

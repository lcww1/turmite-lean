import TurmiteLean.Highways.SquareCircuit.Itinerary

/-! Grouping lanes by their two residues lets the kernel check one residue
class at a time. Filtering discards only lanes with an empty lookup. -/
namespace TurmiteLean.Highways.SquareCircuit

def inResidue (i j : Int) (a : Lane) : Bool :=
  let b := grid a.atom.pose.cell
  !(i != b.ru || j != b.rv)

theorem book_filter (ls : List Lane) (q : Grid) :
    book ls q=book (ls.filter (inResidue q.ru q.rv)) q := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    by_cases h : inResidue q.ru q.rv a=true
    · cases hq : a.lookup q <;> simp_all [book]
    · have guard : (q.ru != (grid a.atom.pose.cell).ru || q.rv != (grid a.atom.pose.cell).rv)=true := by
        simpa only [inResidue,Bool.not_eq_true',Bool.not_eq_false] using h
      have miss : a.lookup q=none := by simp only [Lane.lookup,guard,ite_true]
      simp_all [book]

def residueCheck (ls : List Lane) (b cap : Nat) (i j : Nat) : Bool :=
  let selected := ls.filter (inResidue i j)
  (indices b).all (fun u => (indices b).all (fun v => localCheck (book selected ⟨u,v,i,j⟩) cap))

theorem ledgers_of_residues {ls : List Lane} {b cap : Nat} (window : Window ls b)
    (ok : ∀ i j : Fin 4, residueCheck ls b cap i j=true) (z : Cell) :
    Good (book ls (grid z)) cap := by
  apply all_ledgers window
  intro u hu
  simp only [rowCheck,List.all_eq_true]
  intro v hv i hi j hj
  have h := ok ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩
  simp only [residueCheck,List.all_eq_true] at h
  rw [book_filter]
  exact h u hu v hv

end TurmiteLean.Highways.SquareCircuit

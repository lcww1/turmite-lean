import TurmiteLean.JoinSplitIdentity
import TurmiteLean.ReconstructionExamples

namespace TurmiteLean.SurgeryComputation
open SequentialRepairing ComponentCardinality GeometricExamples ReconstructionExamples

/-- Bounded computations retain the actual blank-tiling first-return segments. -/
def computedPower (U : Configuration) (F : ExchangedCells) : Nat → F.Port → F.Port
  | 0,p => p
  | n+1,p => computedEndpoint F (localMate U F (computedPower U F n p))
theorem power_computed (U : Configuration) (F : ExchangedCells) (n : Nat) (p : F.Port) :
    (fixedSkeleton blank F (blank_terminates F) U).power n p = computedPower U F n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (SegmentExtraction.matching blank F (blank_terminates F)).mate
      (localMate U F ((fixedSkeleton blank F (blank_terminates F) U).power n p)) = _
    rw [computed_matches_extraction,ih]; rfl

def Connected12 (U : Configuration) (F : ExchangedCells) (p q : F.Port) : Prop :=
  (∃ i : Fin 12, computedPower U F i.val p = q) ∨
  (∃ i : Fin 12, computedPower U F i.val (computedEndpoint F p) = q)
instance connected12Decidable (U : Configuration) (F : ExchangedCells) (p q : F.Port) : Decidable (Connected12 U F p q) :=
  inferInstanceAs (Decidable ((∃ i : Fin 12, computedPower U F i.val p = q) ∨
    (∃ i : Fin 12, computedPower U F i.val (computedEndpoint F p) = q)))

theorem classification (U : Configuration) (F : ExchangedCells) (label : F.Port → Fin n)
    (period : ∀ i s, computedPower U F 12 (indexedPort F i s) = indexedPort F i s)
    (members : ∀ i s j t, Connected12 U F (indexedPort F i s) (indexedPort F j t) ↔
      label (indexedPort F i s) = label (indexedPort F j t)) (p q : F.Port) :
    (fixedSkeleton blank F (blank_terminates F) U).Connected p q ↔ label p = label q := by
  let G := fixedSkeleton blank F (blank_terminates F) U
  have periodAll (p : F.Port) : G.power 12 p = p := by
    obtain ⟨i,s,rfl⟩ := indexed_port_cover F p
    rw [power_computed]; exact period i s
  have orbitCompute (p q : F.Port) : G.Orbit p q ↔ ∃ i : Fin 12, computedPower U F i.val p = q := by
    rw [G.orbit_iff_period_representatives (by decide) (periodAll p) q]
    simp only [G,power_computed]
  rw [G.connected_iff_two_orbits,orbitCompute,orbitCompute]
  change ((∃ i : Fin 12, computedPower U F i.val p = q) ∨
    (∃ i : Fin 12, computedPower U F i.val ((SegmentExtraction.matching blank F (blank_terminates F)).mate p) = q)) ↔ _
  rw [computed_matches_extraction]
  obtain ⟨i,s,rfl⟩ := indexed_port_cover F p
  obtain ⟨j,t,rfl⟩ := indexed_port_cover F q
  exact members i s j t

theorem configuration_count (U : Configuration) (F : ExchangedCells) (agree : AgreeOutside blank U F)
    (label : F.Port → Fin n) (representative : Fin n → F.Port)
    (period : ∀ i s, computedPower U F 12 (indexedPort F i s) = indexedPort F i s)
    (members : ∀ i s j t, Connected12 U F (indexedPort F i s) (indexedPort F j t) ↔
      label (indexedPort F i s) = label (indexedPort F j t))
    (repLabel : ∀ i, label (representative i) = i) : affectedCount U F = n := by
  let e := Examples.quotientClassification (fixedSkeleton blank F (blank_terminates F) U).componentSetoid
    label representative (classification U F label period members) repLabel
  exact affectedCount_eq U F ⟨(intermediateBijection blank U F (blank_terminates F) agree).symm.trans e⟩

def tableLabel (F : ExchangedCells) (table : List (Fin n)) (default : Fin n) (p : F.Port) : Fin n :=
  table.getD (4 * F.cells.idxOf p.cell.val + (Side.enumeration.toFun p.side).val) default
def flatPort (F : ExchangedCells) (i : Fin (4 * F.size)) : F.Port :=
  indexedPort F ⟨i.val / 4,by have := i.isLt; omega⟩ ⟨i.val % 4,by omega⟩
def tableRepresentative (F : ExchangedCells) (table : List (Fin (4 * F.size))) (default : Fin (4 * F.size))
    (i : Fin n) : F.Port := flatPort F (table.getD i.val default)

theorem table_count (U : Configuration) (F : ExchangedCells) (agree : AgreeOutside blank U F)
    (labels : List (Fin n)) (default : Fin n) (reps : List (Fin (4 * F.size))) (fallback : Fin (4 * F.size))
    (period : ∀ i s, computedPower U F 12 (indexedPort F i s) = indexedPort F i s)
    (members : ∀ i s j t, Connected12 U F (indexedPort F i s) (indexedPort F j t) ↔
      tableLabel F labels default (indexedPort F i s) = tableLabel F labels default (indexedPort F j t))
    (repLabel : ∀ i : Fin n, tableLabel F labels default (tableRepresentative F reps fallback i) = i) :
    affectedCount U F = n := configuration_count U F agree _ _ period members repLabel

theorem shared_agrees (F : ExchangedCells) (origin : F.Contains (0,0)) : AgreeOutside blank sharedOld F := by
  intro c hc
  apply single.unchanged_off_set blank
  intro hs
  have he : c = (0,0) := by simpa [single,ExchangedCells.Contains] using hs
  exact hc (he ▸ origin)
theorem shared_stage_agrees (F : ExchangedCells) (origin : F.Contains (0,0)) (order : Order F) (k : Nat) :
    AgreeOutside blank (stage sharedOld order k) F := by
  intro c hc
  exact (stage_agrees sharedOld order k c hc).trans (shared_agrees F origin c hc)
end TurmiteLean.SurgeryComputation

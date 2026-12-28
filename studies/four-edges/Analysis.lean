import Results
import Suffix
import TurmiteLean.Highways.PairedReturns

/- Consequences for the literal 16-colour rule. No phase rotation or seed edit. -/
namespace TurmiteLean.Highways.Islands
open Memory Excursions Short
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

def rule : Word :=
  ⟨[.left,.right,.right,.right,.right,.right,.right,.left,
    .left,.left,.left,.left,.right,.right,.left,.right],by decide⟩

theorem mixed : Mixed rule := by unfold Mixed; decide

theorem not_paired : ¬PairAligned rule := by
  intro h
  have e := h.pair ⟨0, by decide⟩ rfl
  exact (by decide : Rotor.right ≠ Rotor.left) e

/-- Actual failure at a north-facing return, not just failure of the pair test. -/
theorem broken_mirror :
    FailsAt rule 308 ∧ ink rule blank 308 (-1,0) = 0 ∧ ink rule blank 308 (-1,-1) = 15 := by
  have v : pos rule blank 308 = (0,0) ∧ dir rule blank 308 = .north ∧
      ink rule blank 308 (-1,0) = 0 ∧ ink rule blank 308 (-1,-1) = 15 := by decide +kernel
  refine ⟨⟨v.1,v.2.1,?_⟩,v.2.2⟩
  intro mirror
  have e : letter rule (ink rule blank 308 (-1,0)) =
      letter rule (ink rule blank 308 (-1,-1)) := mirror (-1) 0
  rw [v.2.2.1,v.2.2.2] at e
  exact (by decide : letter rule 0 ≠ letter rule 15) e

theorem escapes_forever (N : Nat) (sites : List Cell) :
    ∃ t, N ≤ t ∧ pos rule blank t ∉ sites :=
  escapes mixed (valid_blank rule) N sites

theorem bounded_stay (sites : List Cell) {a b : Nat}
    (stay : ∀ t, a ≤ t → t < b → pos rule blank t ∈ sites) :
    b ≤ a + sites.length * (4 * 16 ^ sites.length) :=
  confinement mixed (valid_blank rule) sites stay

theorem highway_criterion : Highway rule blank ↔ BoundedMemory rule blank :=
  highway_iff_memory mixed (valid_blank rule) paint_blank

theorem deep_criterion : ¬Highway rule blank ↔ DeepRead rule blank :=
  ⟨deep_read mixed (valid_blank rule) paint_blank,fun h => h.wide.no_highway⟩

theorem fork_criterion : ¬Highway rule blank ↔ Branches rule blank :=
  (branches_iff mixed (valid_blank rule) (full_width rule) paint_blank).symm

theorem one_recurrent_cell {z : Cell} (rec : Recurrent rule blank z) :
    DeepRead rule blank := by
  apply deep_criterion.mp
  exact fun h => unbounded_of_closed mixed (valid_blank rule) (full_width rule)
    (closed_of_recurrent (valid_blank rule) rec) (highway_criterion.mp h)

/-- Six consecutive turns of one site distinguish all sixteen local phases. -/
theorem six_identify : ∀ a b : Fin 16,
    (∀ i : Fin 6, letter rule ((a.val+i.val)%16) = letter rule ((b.val+i.val)%16)) → a = b := by
  decide +kernel

theorem predicts_six : Predicts rule 6 := by
  intro c d he
  have h : c = d := six_identify c d he
  rw [h]

theorem smaller_fail : ∀ k : Fin 6, ¬ Predicts rule k.val := by
  unfold Predicts
  decide +kernel

theorem fork_read {a b n : Nat} (f : Fork rule blank a b n) :
    AtSite rule blank a n (n/6) ∨ AtSite rule blank b n (n/6) :=
  locate (valid_blank rule) predicts_six f (by omega)

/-- No sixth successive left turn or seventh successive right turn on a single site. -/
theorem runs : (∀ a : Fin 16, ∃ i : Fin 6, letter rule ((a.val+i.val)%16) = .right) ∧
    (∀ a : Fin 16, ∃ i : Fin 7, letter rule ((a.val+i.val)%16) = .left) ∧
    (∀ i : Fin 5, letter rule ((7+i.val)%16) = .left) ∧
    (∀ i : Fin 6, letter rule ((1+i.val)%16) = .right) := by decide +kernel

def Consecutive (z : Cell) (t : Nat → Nat) (m : Nat) :=
  (∀ i, i < m → pos rule blank (t i) = z) ∧
  ∀ i, i+1 < m → t i < t (i+1) ∧
    ∀ j, t i < j → j < t (i+1) → pos rule blank j ≠ z

theorem local_phase {z t m} (h : Consecutive z t m) (i : Nat) (hi : i<m) :
    old rule blank (t i) = (old rule blank (t 0)+i)%16 := by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt (read_valid (valid_blank rule) (t 0))).symm
  | succ i ih =>
    obtain ⟨lt,skip⟩ := h.2 i hi
    change ink rule blank (t (i+1)) (pos rule blank (t (i+1))) = _
    rw [h.1 _ hi, untouched (show t i + 1 ≤ t (i+1) by omega)
      (fun j l u => skip j l u), next_ink, ite_eq_left (h.1 i (by omega)).symm, ih (by omega)]
    change ((_ % 16) + 1) % 16 = _
    rw [Nat.mod_add_mod,Nat.add_assoc]

theorem corridor_limit {z t m} (h : Consecutive z t m)
    (allL : ∀ i, i<m → turnAt rule blank (t i) = .left) : m ≤ 5 := by
  apply Nat.le_of_not_gt
  intro hm
  obtain ⟨i,hr⟩ := runs.1 ⟨_,read_valid (valid_blank rule) (t 0)⟩
  have e := allL i (by omega)
  unfold turnAt at e
  rw [local_phase h i (by omega),hr] at e
  contradiction

theorem fourth_blocked {z t} (h : Consecutive z t 4)
    (start : old rule blank (t 0) = 9) : turnAt rule blank (t 3) = .right := by
  unfold turnAt
  rw [local_phase h 3 (by decide),start]
  rfl

end TurmiteLean.Highways.Islands


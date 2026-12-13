import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Replay.L65P0
import TurmiteLean.Highways.SingleRight.Replay.L65P1
import TurmiteLean.Highways.SingleRight.Replay.L65P2
import TurmiteLean.Highways.SingleRight.Replay.L65P3
import TurmiteLean.Highways.SingleRight.Replay.L65P4

/-!
# A counterexample from the literal blank tape

The initial state of part 0 is definitionally the all-zero tape with
one north-facing walker at (0,0). Each join identifies the full grid,
including the two stacks, head, clock and column guard.
-/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem recorded65 : Compression.Ledger.row65.Recorded := by
  have joined := chain (chain (chain (chain sr65part0 sr65part1) sr65part2) sr65part3) sr65part4
  exact confirm Compression.Ledger.row65 320 68 8122307 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem length65 :
    Highway (fun i => orbit (word 63) (535619822+i)) 5132 (-2,2) :=
  Compression.Ledger.length65 recorded65

/-- No translation with the proposed lag starts at any time. -/
theorem no3588 (start : Nat) (D : Cell) :
    ¬ PathFrom (orbit (word 63)) start 3588 D :=
  Compression.Ledger.refutation recorded65 start D

/-- The original 21-right entrance cannot occur anywhere on this blank
orbit, even after translating or rotating the proposed entrance. -/
theorem no_first_entrance (t : Nat) (d : Split 63) (F : Frame) :
    ¬ Entry d F (orbit (word 63) t) := by
  intro h
  have event := period h
  apply no3588 t (twice F.unit)
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have eq := event.path j (Nat.zero_le _)
  rw [← orbit_tail] at eq
  simpa only [Nat.add_assoc] using eq

/-- Even the weaker claim about eventual positions alone is false. -/
theorem not_universal_path :
    ¬ (∀ n : Nat, 7 ≤ n → ∃ start D,
      PathFrom (orbit (word (n-2))) start (56*n-52) D) := by
  intro h
  obtain ⟨t,D,p⟩ := h 65 (by decide)
  exact no3588 t D p

/-- The universal blank-start least-period claim, in the same language
as the earlier classification. -/
theorem not_universal :
    ¬ (∀ n : Nat, 7 ≤ n → Compression.HasPeriod (n-2) (56*n-52)) := by
  intro h
  obtain ⟨t,D,p⟩ := h 65 (by decide)
  apply no3588 t D
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e := p.events.path j (Nat.zero_le _)
  simpa only [Nat.add_assoc] using e

end TurmiteLean.Highways.SingleRight.Blank

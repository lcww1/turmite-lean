import TurmiteLean.Highways.PairedReturns

/-! # Recurrent mirror symmetry and exclusion of drifting highways for LLLLRRRRRR -/

namespace TurmiteLean.Highways.LLLLRRRRRR

def rule : Word :=
  ⟨[.left,.left,.left,.left,.right,.right,.right,.right,.right,.right], by decide⟩

/-- The five successive pairs at the physical blank phase are LL, LL, RR, RR, RR. -/
theorem paired : PairAligned rule := ⟨by decide, by decide, by decide⟩

/-- After every time bound, the head returns to the origin facing north and
the full physical colour field agrees across the original entry edge. -/
theorem cofinal_symmetric_returns (bound : Nat) :
    ∃ t, bound ≤ t ∧ (orbit rule t).cell = (0,0) ∧ (orbit rule t).heading = .north ∧
      ∀ x y : Int, (orbit rule t).symbols (x,-1-y) = (orbit rule t).symbols (x,y) :=
  ⟨paired.returnTime bound, paired.returnTime_ge bound, (paired.at_return bound).1,
    (paired.at_return bound).2.1, fun x y => (paired.at_return bound).2.2 (x,y)⟩

theorem mirror_at_every_home_return (t : Nat) (hc : (orbit rule t).cell = (0,0))
    (hh : (orbit rule t).heading = .north) (x y : Int) :
    (orbit rule t).symbols (x,-1-y) = (orbit rule t).symbols (x,y) :=
  paired.mirror_at_home t hc hh (x,y)

/-- Even the head positions alone cannot have an eventual translated block with nonzero drift. -/
theorem no_translated_tail : ¬ TranslatedTail (fun t => (orbit rule t).cell) :=
  paired.no_translated_tail

/-- In the fixed-lag formulation, any eventual displacement must be zero. -/
theorem displacement_zero (start period : Nat) (d : Cell) (hp : 0 < period)
    (lag : ∀ t, start ≤ t → (orbit rule (t+period)).cell =
      PrefixCertificate.shift d 1 (orbit rule t).cell) : d = (0,0) := by
  exact Decidable.byContradiction fun nonzero =>
    no_translated_tail (translatedTail_of_lag _ start period d hp nonzero lag)

end TurmiteLean.Highways.LLLLRRRRRR

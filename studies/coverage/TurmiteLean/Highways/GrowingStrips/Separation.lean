import TurmiteLean.Highways.GrowingStrips.Family
import TurmiteLean.Highways.PairedReturns

/-! The three mechanisms give incompatible conclusions on the same physical
blank-start head. These statements quantify over certificates and turn words. -/
namespace TurmiteLean.Highways.GrowingStrips
open PrefixCertificate

/-- A checked highway word and each of its suffix extensions have nonzero
translation even when only the head position is observed. -/
theorem checked_highway_tail {p : PrefixCertificate.Pattern} (ok : Checked p)
    (tail : List Rotor) : TranslatedTail (fun t => (orbit (p.word tail) t).cell) := by
  refine ⟨p.start,p.period,ok.period_pos,p.drift,ok.drift_ne_zero,?_⟩
  intro k j hj
  have h := blank_highway ok tail k j hj
  rw [same_trace_from_blank ok [] tail (p.start+j)] at h
  exact congrArg Reading.cell h

theorem highway_opening_incompatible {c : Case} (v : Verified c)
    {p : PrefixCertificate.Pattern} (ok : Checked p) (tail : List Rotor) :
    ¬ Agrees c.opening (p.word tail) := fun a => no_highway v a (checked_highway_tail ok tail)

/-- No word with cofinal returns to its origin can realize a verified strip. -/
theorem strip_excludes_home_returns {c : Case} (v : Verified c) {w : Word}
    (a : Agrees c.opening w) : ∃ s, ∀ t ≥ s, (orbit w t).cell ≠ (0,0) := by
  obtain ⟨s,far⟩ := escapes v a 0
  refine ⟨s,?_⟩
  intro t ht home
  have h := far t ht
  rw [home] at h
  have zero (d : Side) : (view d (0,0)).2=0 := by cases d <;> decide
  rw [zero] at h
  omega

theorem paired_opening_incompatible {c : Case} (v : Verified c) {w : Word}
    (paired : PairAligned w) : ¬ Agrees c.opening w := by
  intro a
  obtain ⟨s,gone⟩ := strip_excludes_home_returns v a
  exact gone _ (paired.returnTime_ge s) (paired.at_return s).1

theorem paired_cannot_extend_highway {p : PrefixCertificate.Pattern} (ok : Checked p)
    (tail : List Rotor) : ¬ PairAligned (p.word tail) :=
  fun paired => paired.no_translated_tail (checked_highway_tail ok tail)

end TurmiteLean.Highways.GrowingStrips

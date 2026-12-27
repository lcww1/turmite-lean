import TurmiteLean.Highways.PlateauEighteenLap.F1QSchedule

/-!
# A necessary bound for the offsets of the link S₂-Q₂ when the north weight of T is at least 7

**General helper.** `outer_corner_forces18` holds for every lap t of the actual blank history and both orientations b. It assumes
no return, clock or schedule.

**Conditional scope of the F1 result.** The premises of `f1_large_F_restriction` are those of `f1_large_outer_schedule`: odd returns
`u` and `v` = u + 18 of the actual blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset E = 0,
no visit to V at E, some double visit to J in [u, v), u at the offset 5, and T of north weight at least 7. None of them is derived
here. The conclusion is a necessary condition on such a hypothetical pair, for both physical orientations b, both values 0 and 2
of the offset D, and both weights 7 and 8.

**Notation.** As in `F1OuterSplit`, with m = `pairSide b`. The cells R and T lie three and four steps from the origin in the
direction m, S and Q lie above them, and S₂, Q₂ lie above S, Q. F is the link S₂-Q₂, the side m of S₂. Offsets k refer to
`lap18 u p k` and are not stages.

**Argument.** The upper end of R-T is eligible when the lap uses R-T. It is also eligible when the lap crosses row zero
at neither R nor X, since then the lower end is ineligible. The upper end of R-T is the lower end of S-Q, and the upper end
of S-Q is the lower end of F. In either case a use of F forces S-Q.

Offset 0 is allowed directly. At a nonzero offset, a lap using F cannot be a reflected loop, so it is active and misses
the south side of X. If it crosses at R without using R-T, the two schedules force offset 2. In all remaining nonzero
cases it uses S-Q, whose offsets are 10, 17, D, 3.

**Limitations.** The list 10, 17, 0, 2, 3 is only an upper bound. It is not claimed that F is used at any of these offsets. No
schedule of the link V₂-J₂ is assumed or excluded, and it is not shown that such a return pair occurs, or that none does. No stage
is evaluated.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- **The corners above R-T, for one lap.** If the link R-T is used, or row zero is crossed neither at R nor at X, then a use of
the link S₂-Q₂ forces the link S-Q. -/
theorem outer_corner_forces18 (t : Nat) (b : Rotor)
    (hT : OnGamma (lapIter t Parity.blank) ⟨cellT18 b,(pairSide b).opposite⟩ ∨
      (¬ OnGamma (lapIter t Parity.blank) ⟨cellR18 b,Side.south⟩ ∧
       ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩))
    (hF : OnGamma (lapIter t Parity.blank) ⟨above18 (cellS18 b),pairSide b⟩) :
    OnGamma (lapIter t Parity.blank) ⟨cellS18 b,pairSide b⟩ := by
  obtain ⟨f, hf⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  have step := corner_eligibility_step (tiling (lapIter t Parity.blank)) axisEdge f hf
  -- the upper end of R-T is eligible
  have up : CornerEligible18 axisEdge f (cornerHigh ⟨cellT18 b,(pairSide b).opposite⟩) := by
    by_cases g : OnGamma (lapIter t Parity.blank) ⟨cellT18 b,(pairSide b).opposite⟩
    · exact ((step _).1 g).2
    · refine ((step _).2 g).mpr fun low => ?_
      obtain ⟨nR, nX⟩ := hT.resolve_left g
      obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
      cases b
      · have r : a ≠ -3 := fun e => nR ((hc (-3)).mpr (Or.inr e.symm))
        have x : a ≠ -1 := fun e => nX ((hc (-1)).mpr (Or.inr e.symm))
        have w := (corner_eligibility_iff _ axisEdge a ha hc f hf (-4) (by decide) (by decide)).2.mp low
        unfold EastOK at w
        omega
      · have r : a ≠ 3 := fun e => nR ((hc 3).mpr (Or.inr e.symm))
        have x : a ≠ 1 := fun e => nX ((hc 1).mpr (Or.inr e.symm))
        have w := (corner_eligibility_iff _ axisEdge a ha hc f hf 4 (by decide) (by decide)).1.mp low
        unfold WestOK at w
        omega
  have e1 : cornerHigh ⟨cellT18 b,(pairSide b).opposite⟩ = cornerLow ⟨cellS18 b,pairSide b⟩ := by cases b <;> decide
  have e2 : cornerHigh ⟨cellS18 b,pairSide b⟩ = cornerLow ⟨above18 (cellS18 b),pairSide b⟩ := by cases b <;> decide
  rw [e1] at up
  exact upper_corner_forces_side _ _ f hf _ _ up (Or.inl e2) hF

/-- **The offsets of F.** The link S₂-Q₂ can be used only at the offsets 10, 17, 0, 2, 3. This is a necessary bound and not a
schedule. -/
theorem f1_large_F_restriction (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∀ k, k < 18 →
      OnGamma (lapIter (lap18 u p k) Parity.blank)
        ⟨above18 (cellS18 b), pairSide b⟩ → k ∈ [10,17,0,2,3] := by
  intro k hk hF
  obtain ⟨D, ⟨hD, sR, -, inT, -⟩, ⟨-, -, sq, -⟩, -⟩ :=
    f1_large_outer_schedule u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  replace sR := sR k hk
  replace inT := inT k hk
  replace sq := sq k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sR inT sq ⊢
  by_cases k0 : k = 0
  · omega
  -- a lap with a use of F has no reflected loop, so it is active
  have act : ActiveLap (lap18 u p k) := Classical.byContradiction fun na => by
    obtain ⟨-, -, -, -, -, -, -, loops, -⟩ := hl.2 k hk
    have l : WestLoopAt (lap18 u p k) ∨ EastLoopAt (lap18 u p k) := by
      have := loops k0 na
      cases b
      · exact this
      · exact this.symm
    exact (visitCount_zero_iff _ _).mp (reflected_loop_above_zero _ l (above18 (cellS18 b)) (by cases b <;> decide)) _ hF
  have nX : ¬ OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨pairCell b,Side.south⟩ := fun g =>
    (outer_row_step (lap18 u p k) b).2.2.2 g act
  by_cases gT : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellT18 b,(pairSide b).opposite⟩
  · have := sq.mp (outer_corner_forces18 _ b (Or.inl gT) hF)
    omega
  · by_cases gR : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellR18 b,Side.south⟩
    · have a := sR.mp gR
      have n : ¬ (k = 10 ∨ k = 11 ∨ k = D ∨ k = 3) := fun c => gT (inT.mpr c)
      omega
    · have := sq.mp (outer_corner_forces18 _ b (Or.inr ⟨gR, nX⟩) hF)
      omega

end TurmiteLean.Highways.PlateauEighteenLap

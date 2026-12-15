import TurmiteLean.Parity.RingLegs

/-! The sharp bound for a light elbow is sixteen immediate returns.
When a boundary site has all four neighbours in K, every interior
read returns immediately, independently of the turn cycle. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

theorem readings (σ : SymbolField) (K : Cell → Bool) (c : Cell) (a n : Nat) :
    let H := hits σ K c a n
    H true true + H false false + (H true false + H false true) =
      departureCount σ (a+1) n c := by
  induction n with
  | zero => simp [hits,departureCount_zero]
  | succ n ih =>
    simp only [hits,countP_range_succ] at ih ⊢
    simp [visit] at ih
    by_cases h : (W σ (a+1+n)).cell = c
    · rw [departureCount_succ_of_eq _ _ _ _ h]
      rw [show a+1+n = a+n+1 by omega] at h
      cases l : inside σ K (a+n) <;> cases r : inside σ K (a+n+2) <;>
        simp only [visit,h,l,r,decide_true,Bool.true_and] <;> simp <;> omega
    · rw [departureCount_succ_of_ne _ _ _ _ h]
      rw [show a+1+n = a+n+1 by omega] at h
      simp [visit,h]
      omega

theorem bounded (σ : SymbolField) (K : Cell → Bool) (c : Cell) (i o : Side)
    (corner : Elbow K c i o) (a n : Nat)
    (light : departureCount σ a (n+2) c ≤ 32) :
    let H := hits σ K c a n
    H true true + H false false ≤ 16 ∧ H true false + H false true ≤ 16 := by
  have count := readings σ K c a n
  have b := through_bound σ K c i o corner a n
  have outer := departureCount_add σ a 1 (n+1) c
  rw [show 1+(n+1) = n+2 by omega,departureCount_add σ (a+1) n 1 c] at outer
  dsimp only at count b ⊢
  by_cases full : departureCount σ (a+1) n c = 32
  · have eq := W_symbols_interval σ (a+1) n c
    change (W σ (a+1+n)).symbols c = (W σ (a+1)).symbols c +
      increment (departureCount σ (a+1) n c) at eq
    have cycle : ∀ s : Symbol, s + increment 32 = s := by decide
    rw [full,cycle,show a+1+n = a+n+1 by omega] at eq
    have exactCount := balance σ K c i o corner a n
    dsimp only at exactCount
    rw [eq] at exactCount
    omega
  · omega

theorem surrounded (σ : SymbolField) (K : Cell → Bool) (c : Cell) (a n : Nat)
    (all : ∀ d, K (neighbour c d) = true) :
    hits σ K c a n true true = departureCount σ (a+1) n c := by
  unfold hits departureCount
  apply congrArg (fun f => (List.range n).countP f)
  funext j
  rw [show a+1+j = a+j+1 by omega]
  by_cases h : (W σ (a+j+1)).cell = c
  · have before : inside σ K (a+j) = true := by
      unfold inside
      rw [W_pred_cell σ (a+j),h]
      exact all _
    have after : inside σ K (a+j+2) = true := by
      change K (neighbour (W σ (a+j+1)).cell (exitSide (W σ (a+j+1)))) = true
      rw [h]
      exact all _
    simp [visit,before,after,h]
  · simp [visit,h]

/-- A detour via another boundary site or a detached heavy cell
prevents a compulsory crossing from automatically paying ring two. -/
def OutsideStep (N : Cell → Nat) (x : Cell) :=
  Boundary N x ∨ Second N x ∨ (32 < N x ∧ ¬ Core N x)

private theorem classify (N : Cell → Nat) (c z : Cell) (edge : Adjacent c z)
    (first : Boundary N c) (away : ¬ Core N z) (pos : 0 < N z) :
    OutsideStep N z := by
  by_cases b : Boundary N z
  · exact .inl b
  rcases Nat.lt_or_ge 32 (N z) with big|small
  · exact .inr (.inr ⟨big,away⟩)
  · exact .inr (.inl ⟨pos,small,b,c,first,edge⟩)

/-- Two reads after a short return through an elbow, one and only one
of the two neighbours used by the walk is outside the core. -/
theorem reset (σ : SymbolField) (a n : Nat) (K : Cell → Bool) (c : Cell) (i o : Side)
    (test : ∀ z, K z = true ↔ Core (departureCount σ a n) z)
    (first : Boundary (departureCount σ a n) c) (corner : Elbow K c i o)
    (t d : Nat) (lo : a ≤ t) (stop : t+d+2 < a+n)
    (back : visit σ K c t true true = true) (next : (W σ (t+d+1)).cell = c)
    (two : departureCount σ (t+1) d c = 2) :
    let N := departureCount σ a n
    let x := (W σ (t+d)).cell
    let y := (W σ (t+d+2)).cell
    (Core N x ∧ ¬ Core N y ∧ OutsideStep N y) ∨
    (Core N y ∧ ¬ Core N x ∧ OutsideStep N x) := by
  simp only [visit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at back
  have flip := (two_later σ K c i o corner t d back.1.1 next two).mp
    (back.1.2.trans back.2.symm)
  have prev : Adjacent c (W σ (t+d)).cell := by
    rw [← next]
    exact ⟨_,(W_pred_cell σ (t+d)).symm⟩
  have succ : Adjacent c (W σ (t+d+2)).cell := by
    rw [← next]
    exact ⟨exitSide (W σ (t+d+1)),rfl⟩
  have pos (j : Nat) (l : a ≤ j) (r : j < a+n) :
      0 < departureCount σ a n (W σ j).cell :=
    departureCount_pos σ a n _ (j-a) (by omega) (by rw [show a+(j-a) = j by omega])
  unfold inside at flip
  by_cases hx : K (W σ (t+d)).cell = true
  · have away : ¬ Core (departureCount σ a n) (W σ (t+d+2)).cell :=
      fun h => flip (hx.trans ((test _).mpr h).symm)
    exact .inl ⟨(test _).mp hx,away,classify _ _ _ succ first away (pos _ (by omega) stop)⟩
  · have away : ¬ Core (departureCount σ a n) (W σ (t+d)).cell := fun h => hx ((test _).mpr h)
    have hy : K (W σ (t+d+2)).cell = true := by grind
    exact .inr ⟨(test _).mp hy,away,classify _ _ _ prev first away (pos _ (by omega) (by omega))⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

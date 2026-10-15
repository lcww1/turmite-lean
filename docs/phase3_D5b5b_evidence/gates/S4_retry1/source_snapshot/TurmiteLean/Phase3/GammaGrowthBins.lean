import TurmiteLean.Phase3.GammaFlankingBounds

namespace TurmiteLean.Phase3
open BoundingBox

def inclusiveWidth : OptionalBox → Nat
  | none => 0
  | some b => (b.xmax-b.xmin+1).toNat

def inclusiveHeight : OptionalBox → Nat
  | none => 0
  | some b => (b.ymax-b.ymin+1).toNat

def inclusiveDiameter (b : OptionalBox) : Nat := max (inclusiveWidth b) (inclusiveHeight b)

def StrictBoxGrowth (base target : OptionalBox) : Prop := Below base target ∧ base ≠ target

def InScaleBin (t : Nat → Nat) (k : Nat) (b : OptionalBox) : Prop :=
  b ≠ none ∧ t k ≤ inclusiveDiameter b ∧ inclusiveDiameter b < t (k+1)

def BinPromotion (t : Nat → Nat) (base target : OptionalBox) : Prop :=
  ∃ k l, InScaleBin t k base ∧ InScaleBin t l target ∧ k < l

/-- No logarithm or default bin is assigned to the empty box. -/
theorem empty_unbinned (t : Nat → Nat) (k : Nat) : ¬ InScaleBin t k none := fun h => h.1 rfl

theorem inclusive_dimensions_positive (b : BoundingBox) :
    0 < inclusiveWidth (some b) ∧ 0 < inclusiveHeight (some b) := by
  have := b.validX; have := b.validY
  simp only [inclusiveWidth,inclusiveHeight]
  omega

theorem inclusive_diameter_positive (b : OptionalBox) (nonempty : b ≠ none) : 0 < inclusiveDiameter b := by
  cases b with
  | none => exact False.elim (nonempty rfl)
  | some b => have := inclusive_dimensions_positive b; unfold inclusiveDiameter; omega

theorem below_nonempty {a b : OptionalBox} (nonempty : a ≠ none) (below : Below a b) : b ≠ none := by
  cases a <;> cases b <;> simp_all [Below]

theorem inclusive_dimensions_monotone (a b : OptionalBox) (below : Below a b) :
    inclusiveWidth a ≤ inclusiveWidth b ∧ inclusiveHeight a ≤ inclusiveHeight b := by
  cases a with
  | none => simp [inclusiveWidth,inclusiveHeight]
  | some a =>
    cases b with
    | none => exact False.elim below
    | some b =>
      have := a.validX; have := a.validY; have := b.validX; have := b.validY
      simp only [inclusiveWidth,inclusiveHeight,Below] at *
      omega

theorem inclusive_diameter_monotone (a b : OptionalBox) (below : Below a b) :
    inclusiveDiameter a ≤ inclusiveDiameter b := by
  have := inclusive_dimensions_monotone a b below
  unfold inclusiveDiameter
  omega

theorem threshold_mono (t : Nat → Nat) (inc : ∀ i j, i < j → t i < t j)
    (i j : Nat) (le : i ≤ j) : t i ≤ t j := by
  by_cases he : i = j
  · subst j; exact Nat.le_refl _
  · have := inc i j (by omega); omega

theorem scale_bin_unique (t : Nat → Nat) (inc : ∀ i j, i < j → t i < t j)
    (b : OptionalBox) (i j : Nat) (hi : InScaleBin t i b) (hj : InScaleBin t j b) : i = j := by
  by_cases lt : i < j
  · have := threshold_mono t inc (i+1) j (by omega); have := hi.2.2; have := hj.2.1; omega
  · by_cases gt : j < i
    · have := threshold_mono t inc (j+1) i (by omega); have := hj.2.2; have := hi.2.1; omega
    · omega

/-- Existence with its full uniqueness clause, using only the core library. -/
theorem scale_bin_exists_unique (t : Nat → Nat) (start : t 0 = 1)
    (inc : ∀ i j, i < j → t i < t j) (unbounded : ∀ n, ∃ k, n < t k)
    (b : OptionalBox) (nonempty : b ≠ none) :
    ∃ k, InScaleBin t k b ∧ ∀ j, InScaleBin t j b → j = k := by
  obtain ⟨j,hj,minimal⟩ := exists_least_nat (fun j => inclusiveDiameter b < t j) (unbounded _)
  have positive := inclusive_diameter_positive b nonempty
  have jne : j ≠ 0 := by intro he; rw [he,start] at hj; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jne
  have lower : t k ≤ inclusiveDiameter b := by have := minimal k (by omega); omega
  have bin : InScaleBin t k b := ⟨nonempty,lower,hj⟩
  exact ⟨k,bin,fun l hl => scale_bin_unique t inc b l k hl bin⟩

theorem scale_bin_index_lower_iff (t : Nat → Nat) (inc : ∀ i j, i < j → t i < t j)
    (b : OptionalBox) (l n : Nat) (bin : InScaleBin t l b) :
    n ≤ l ↔ t n ≤ inclusiveDiameter b := by
  constructor
  · intro le; exact Nat.le_trans (threshold_mono t inc n l le) bin.2.1
  · intro lower
    by_cases le : n ≤ l
    · exact le
    · have := threshold_mono t inc (l+1) n (by omega); have := bin.2.2; omega

theorem scale_bin_reaches_iff (t : Nat → Nat) (start : t 0 = 1)
    (inc : ∀ i j, i < j → t i < t j) (unbounded : ∀ n, ∃ k, n < t k)
    (b : OptionalBox) (nonempty : b ≠ none) (n : Nat) :
    (∃ l, InScaleBin t l b ∧ n ≤ l) ↔ t n ≤ inclusiveDiameter b := by
  constructor
  · rintro ⟨l,hl,hn⟩; exact (scale_bin_index_lower_iff t inc b l n hl).mp hn
  · intro hn
    obtain ⟨l,hl,_⟩ := scale_bin_exists_unique t start inc unbounded b nonempty
    exact ⟨l,hl,(scale_bin_index_lower_iff t inc b l n hl).mpr hn⟩

theorem bin_equal_iff_threshold (t : Nat → Nat) (k : Nat) (base target : OptionalBox)
    (below : Below base target) (bin : InScaleBin t k base) :
    InScaleBin t k target ↔ inclusiveDiameter target < t (k+1) :=
  ⟨fun h => h.2.2,fun upper => ⟨below_nonempty bin.1 below,
    Nat.le_trans bin.2.1 (inclusive_diameter_monotone base target below),upper⟩⟩

theorem bin_promoted_iff_threshold (t : Nat → Nat) (start : t 0 = 1)
    (inc : ∀ i j, i < j → t i < t j) (unbounded : ∀ n, ∃ k, n < t k)
    (k : Nat) (base target : OptionalBox) (below : Below base target) (bin : InScaleBin t k base) :
    BinPromotion t base target ↔ t (k+1) ≤ inclusiveDiameter target := by
  constructor
  · rintro ⟨j,l,hj,hl,hlt⟩
    have equal := scale_bin_unique t inc base j k hj bin
    subst j
    exact (scale_bin_index_lower_iff t inc target l (k+1) hl).mp (by omega)
  · intro lower
    obtain ⟨l,hl,le⟩ := (scale_bin_reaches_iff t start inc unbounded target (below_nonempty bin.1 below) (k+1)).mpr lower
    exact ⟨k,l,bin,hl,by omega⟩

theorem bin_promotion_increases_diameter (t : Nat → Nat) (inc : ∀ i j, i < j → t i < t j)
    (base target : OptionalBox) (promotion : BinPromotion t base target) :
    inclusiveDiameter base < inclusiveDiameter target := by
  obtain ⟨k,l,hk,hl,lt⟩ := promotion
  have := threshold_mono t inc (k+1) l (by omega)
  have := hk.2.2; have := hl.2.1
  omega

theorem bin_promotion_implies_strict_growth (t : Nat → Nat) (inc : ∀ i j, i < j → t i < t j)
    (base target : OptionalBox) (below : Below base target) (promotion : BinPromotion t base target) :
    StrictBoxGrowth base target := by
  refine ⟨below,?_⟩
  have lt := bin_promotion_increases_diameter t inc base target promotion
  intro equal
  rw [equal] at lt
  exact Nat.lt_irrefl _ lt

def dyadicThreshold (k : Nat) : Nat := 2^k

theorem dyadic_start : dyadicThreshold 0 = 1 := rfl

theorem dyadic_increasing (i j : Nat) (lt : i < j) : dyadicThreshold i < dyadicThreshold j :=
  Nat.pow_lt_pow_of_lt (by decide) lt

theorem dyadic_unbounded (n : Nat) : ∃ k, n < dyadicThreshold k := ⟨n,Nat.lt_two_pow_self⟩

theorem dyadic_bin_exists_unique (b : OptionalBox) (nonempty : b ≠ none) :
    ∃ k, InScaleBin dyadicThreshold k b ∧ ∀ j, InScaleBin dyadicThreshold j b → j = k :=
  scale_bin_exists_unique _ dyadic_start dyadic_increasing dyadic_unbounded b nonempty

theorem dyadic_promotion_iff (k : Nat) (base target : OptionalBox)
    (below : Below base target) (bin : InScaleBin dyadicThreshold k base) :
    BinPromotion dyadicThreshold base target ↔ 2^(k+1) ≤ inclusiveDiameter target :=
  bin_promoted_iff_threshold _ dyadic_start dyadic_increasing dyadic_unbounded k base target below bin

theorem dyadic_one_bin_iff (k : Nat) (base target : OptionalBox)
    (below : Below base target) (bin : InScaleBin dyadicThreshold k base)
    (promotion : BinPromotion dyadicThreshold base target) :
    InScaleBin dyadicThreshold (k+1) target ↔ inclusiveDiameter target < 2^(k+2) := by
  have lower := (dyadic_promotion_iff k base target below bin).mp promotion
  exact ⟨fun h => h.2.2,fun upper => ⟨below_nonempty bin.1 below,lower,upper⟩⟩

theorem dyadic_multiple_bins_iff (k : Nat) (target : OptionalBox) (nonempty : target ≠ none) :
    (∃ l, InScaleBin dyadicThreshold l target ∧ k+2 ≤ l) ↔ 2^(k+2) ≤ inclusiveDiameter target :=
  scale_bin_reaches_iff _ dyadic_start dyadic_increasing dyadic_unbounded target nonempty (k+2)

theorem same_bin_not_promoted (t : Nat → Nat) (inc : ∀ i j, i < j → t i < t j)
    (k : Nat) (base target : OptionalBox) (baseBin : InScaleBin t k base) (targetBin : InScaleBin t k target) :
    ¬ BinPromotion t base target := by
  rintro ⟨i,j,hi,hj,lt⟩
  have := scale_bin_unique t inc base i k hi baseBin
  have := scale_bin_unique t inc target j k hj targetBin
  omega

open Phase2 SegmentExtraction SequentialRepairing
variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
variable (γ : MarkedOldOrbit T F h) (star : Star T F h γ)

theorem flanking_same_bin_iff (O : GammaReturnOrbitClass T F h γ star) (J : Interval T F h)
    (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = gammaReturnToFinal T F h γ star O)
    (k : Nat) (base : InScaleBin dyadicThreshold k (flankingBox T F h J)) :
    InScaleBin dyadicThreshold k (gammaReturnBox T F h γ star O) ↔
      inclusiveDiameter (gammaReturnBox T F h γ star O) < 2^(k+1) :=
  bin_equal_iff_threshold _ k _ _ (gamma_return_flanking_box T F h γ star O J member) base

theorem flanking_promotion_iff (O : GammaReturnOrbitClass T F h γ star) (J : Interval T F h)
    (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = gammaReturnToFinal T F h γ star O)
    (k : Nat) (base : InScaleBin dyadicThreshold k (flankingBox T F h J)) :
    BinPromotion dyadicThreshold (flankingBox T F h J) (gammaReturnBox T F h γ star O) ↔
      2^(k+1) ≤ inclusiveDiameter (gammaReturnBox T F h γ star O) :=
  dyadic_promotion_iff k _ _ (gamma_return_flanking_box T F h γ star O J member) base

end TurmiteLean.Phase3

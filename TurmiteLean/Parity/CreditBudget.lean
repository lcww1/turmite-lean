import TurmiteLean.Parity.CreditLaps

/-! Force joint visits using only two marginal counts in each class of
laps. For the converse obstruction even perfect coincidence cannot
supply more than three credits per site in the two rings. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

abbrev Test := Nat → Bool

def joint (s b : Test) (j : Nat) := s j && b j

/-- Classwise pigeonhole bound. Each missed supplier can spoil at
most one centre occurrence at a particular destination. -/
theorem class_bound (s b : Test) (l : List Nat) :
    (l.filter b).length - (l.filter fun i => !s i).length ≤
      (l.filter (joint s b)).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases a : s i <;> cases c : b i <;>
      simp only [joint,a,c,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons] at * <;> omega

def forced (s b : Test) (bins : List (List Nat)) :=
  (bins.map fun l => (l.filter b).length - (l.filter fun j => !s j).length).sum

theorem classes_bound (s b : Test) (bins : List (List Nat)) :
    forced s b bins ≤ (bins.flatten.filter (joint s b)).length := by
  induction bins with
  | nil => simp [forced]
  | cons l bins ih =>
    rw [List.flatten_cons,List.filter_append,List.length_append]
    exact Nat.add_le_add (class_bound s b l) ih

def floor3 (s : Test) (b : Cell → Test) (bins : List (List Nat)) (zs : List Cell) :=
  (zs.map fun z => min 3 (forced s (b z) bins)).sum

def hits (s : Test) (b : Cell → Test) (bins : List (List Nat)) (z : Cell) :=
  bins.flatten.filter (joint s (b z))

theorem credit_lower (s : Test) (b : Cell → Test) (bins : List (List Nat)) (zs : List Cell) :
    floor3 s b bins zs ≤ mass 3 zs (hits s b bins) := by
  induction zs with
  | nil => simp [floor3,mass]
  | cons z zs ih =>
    have clip (u v : Nat) (h : u ≤ v) : min 3 u ≤ min 3 v := by omega
    exact Nat.add_le_add (clip _ _ (classes_bound s (b z) bins)) ih

def defects (zs : List Cell) (js : Cell → List Nat) (k : Nat) :=
  (zs.filter fun z => (js z).length == k).length

/-- Include all destinations, even those with no qualifying lap. -/
theorem accounting (zs : List Cell) (js : Cell → List Nat) :
    mass 3 zs js + 3*defects zs js 0 + 2*defects zs js 1 + defects zs js 2 =
      3*zs.length := by
  induction zs with
  | nil => simp [mass,defects]
  | cons z zs ih =>
    simp only [mass,tally,defects,List.map_cons,List.sum_cons,List.filter_cons,
      beq_iff_eq,List.length_cons] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

variable {σ : SymbolField} {hb : BlockAligned σ} {a n : Nat} {os : List Offer}

open Classical Excursion

noncomputable def source (σ : SymbolField) (a n : Nat) (os : List Offer) (i : Nat) :=
  decide (∃ c ∈ (active σ a n os).flatMap Offer.sites, ∃ d, Bracket (mask σ i) c d)

noncomputable def centreHit (σ : SymbolField) (a n : Nat) (z : Cell) (i : Nat) :=
  let N := departureCount σ a n
  decide (∃ x, (∃ d, Bracket (mask σ i) x d) ∧ Adjacent x z ∧ N z ≤ 32 ∧
    (Core N x ∨ (Boundary N x ∧ ¬ Boundary N z)))

noncomputable def qualifying (σ : SymbolField) (a n : Nat) (os : List Offer)
    (bins : List (List Nat)) := hits (source σ a n os) (centreHit σ a n) bins

theorem qualifying_iff {bins : List (List Nat)}
    (internal : ∀ i ∈ bins.flatten, Inside σ hb a n i) (z : Cell) (i : Nat) :
    i ∈ qualifying σ a n os bins z ↔ i ∈ bins.flatten ∧ Exposes σ hb a n os i z := by
  simp only [qualifying,hits,List.mem_filter,joint,Bool.and_eq_true,source,centreHit,
    decide_eq_true_eq]
  exact and_congr_right fun h => (exposes_iff (internal i h) z).symm

noncomputable def exposureLaps (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (os : List Offer) (laps : List Nat) (z : Cell) :=
  laps.filter fun i => decide (Exposes σ hb a n os i z)

/-- Avoid counting any lap twice, even across different classes. -/
theorem exposure_nodup {laps : List Nat} (nd : laps.Nodup) (z : Cell) :
    (exposureLaps σ hb a n os laps z).Nodup := nd.filter _

theorem lists_equal {bins : List (List Nat)}
    (internal : ∀ i ∈ bins.flatten, Inside σ hb a n i) :
    qualifying σ a n os bins = exposureLaps σ hb a n os bins.flatten := by
  funext z
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [joint,Bool.and_eq_true,source,centreHit,decide_eq_true_eq]
  exact (exposes_iff (internal i hi) z).symm

/-- Lower bound in terms of two *separate* histograms in every class.
The two witnesses need not be provided on the same lap. The right
side also has a sharp capacity and an exact deficit formula. -/
theorem sandwich {bins : List (List Nat)}
    (internal : ∀ i ∈ bins.flatten, Inside σ hb a n i) :
    let zs := bothRings σ a n
    let js := exposureLaps σ hb a n os bins.flatten
    floor3 (source σ a n os) (centreHit σ a n) bins zs ≤ mass 3 zs js ∧
      mass 3 zs js ≤ 3*zs.length ∧ 3*zs.length ≤ 3*(pool 32 (trace σ a n)).length := by
  intro zs js
  refine ⟨?_,?_,?_⟩
  · unfold js
    rw [← lists_equal internal]
    exact credit_lower _ _ _ _
  · have := accounting zs js
    omega
  · simp only [zs,bothRings,List.length_append]
    exact Nat.mul_le_mul_left _ (ring_area σ a n)

/-- Instantiation with the original heavy cost. The partition can
use lengths, numbers of single sites, or any other disjoint bins. -/
theorem three_of_marginals (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (bins : List (List Nat)) (nd : bins.flatten.Nodup)
    (internal : ∀ i ∈ bins.flatten, Inside σ hb a n i) :
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks (lapPartition σ hb a n)
    let H := heavyCost (isLight σ a n) os
    let zs := bothRings σ a n
    let js := exposureLaps σ hb a n os bins.flatten
    3*(H*H) ≤ floor3 (source σ a n os) (centreHit σ a n) bins zs →
      (∀ z, (js z).Nodup) ∧ 3*(H*H) ≤ mass 3 zs js ∧ H*H ≤ zs.length := by
  intro os H zs js rich
  obtain ⟨lo,hi,_⟩ := sandwich (os := os) internal
  have ok : 3*(H*H) ≤ mass 3 zs js := Nat.le_trans rich lo
  exact ⟨fun z => exposure_nodup nd z,ok,by unfold zs js at *; omega⟩

/-- Independent of free-lap exclusions, supplier alignment or the
choice of a subcollection. Applies even to partial-lap witnesses. -/
theorem impossible {S js H} (w : Supports σ hb a n os S js)
    (small : (bothRings σ a n).length < H*H ∨ (pool 32 (trace σ a n)).length < H*H) :
    mass 3 S js < 3*(H*H) := by
  have cap := (overlap w 3).1
  have area : (bothRings σ a n).length ≤ (pool 32 (trace σ a n)).length := by
    rw [bothRings,List.length_append]
    exact ring_area σ a n
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

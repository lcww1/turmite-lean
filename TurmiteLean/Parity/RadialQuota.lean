import TurmiteLean.Parity.RadialMatching

/-! Local radial budgets. The 512-wide demand bands use disjoint
supply bands, shifted twelve levels inward. This test is separate
from matching an individual landing with a particular radius. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

def charges (es : List Event) := es.map fun e => landing e / 512
def stock (xs : List Cell) := xs.map fun x => (level x + 12) / 512

private def subtotal (labels bins : List Nat) :=
  (bins.map fun i => labels.count i).sum

private theorem add_label (labels bins : List Nat) (k : Nat) (nd : bins.Nodup) :
    subtotal (k::labels) bins = subtotal labels bins + if k ∈ bins then 1 else 0 := by
  induction bins with
  | nil => simp [subtotal]
  | cons b bs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have recEq := ih tail
    by_cases eq : k = b
    · subst k
      simp [subtotal,List.count_cons,no] at recEq ⊢
      omega
    · simp [subtotal,List.count_cons,eq] at recEq ⊢
      omega

private theorem subtotal_le (labels bins : List Nat) (nd : bins.Nodup) :
    subtotal labels bins ≤ labels.length := by
  induction labels with
  | nil => induction bins <;> simp_all [subtotal]
  | cons k ks ih =>
    rw [add_label _ _ _ nd,List.length_cons]
    split <;> omega

private theorem subtotal_eq (labels bins : List Nat) (nd : bins.Nodup) (sub : labels ⊆ bins) :
    subtotal labels bins = labels.length := by
  induction labels with
  | nil => induction bins <;> simp_all [subtotal]
  | cons k ks ih =>
    have mem : k ∈ bins := sub (by simp)
    rw [add_label _ _ _ nd,ite_eq_left mem,ih (fun _ h => sub (List.mem_cons_of_mem k h))]
    rfl

/-- The exact shortfall over the supplied categories. Surplus in one
category does not offset a shortfall in another one. -/
def missing (q : Nat) (ds vs bins : List Nat) :=
  (bins.map fun i => q * ds.count i - vs.count i).sum

private theorem sum_bound (q : Nat) (ds vs bins : List Nat) :
    q * subtotal ds bins ≤ subtotal vs bins + missing q ds vs bins := by
  induction bins with
  | nil => simp [subtotal,missing]
  | cons b bs ih =>
    simp only [subtotal,missing,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

def deficit (q : Nat) (es : List Event) (xs : List Cell) :=
  missing q (charges es) (stock xs) (charges es).eraseDups

theorem budget (q : Nat) (es : List Event) (xs : List Cell) :
    q * es.length ≤ xs.length + deficit q es xs := by
  have nd := distinct_keys (charges es)
  have pay := sum_bound q (charges es) (stock xs)
  have sub : charges es ⊆ (charges es).eraseDups := fun _ h => List.mem_eraseDups.mpr h
  have bound := pay (charges es).eraseDups
  rw [subtotal_eq _ _ nd sub] at bound
  have le := subtotal_le (stock xs) _ nd
  have left : (charges es).length = es.length := List.length_map _
  have right : (stock xs).length = xs.length := List.length_map _
  rw [left] at bound
  rw [right] at le
  exact Nat.le_trans bound (Nat.add_le_add_right le _)

/-- Counts, rather than membership in a support bounding box. -/
theorem band_count (S : List Cell) (k : Nat) :
    (stock S).count k + above level (512*k+500) S =
    above level (512*k-12) S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [stock,List.map_cons,List.count_cons,beq_iff_eq,above,
      List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem band_subset {xs S : List Cell} (clean : xs.Nodup) (sub : xs ⊆ S) (k : Nat) :
    (stock xs).count k ≤ (stock S).count k := by
  simp only [stock,List.count_eq_countP,List.countP_map]
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (clean.filter _)
  intro x h
  obtain ⟨m,test⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨sub m,test⟩

/-- Every complete band strictly inside a charge contains at least
750 sites, or 768 after band zero. The shortfall of 18 at the
origin comes from truncating the inward shift. -/
theorem inner_band {σ : SymbolField} {a n u g v k : Nat} {e : Event}
    (trip : Trip σ a n e u g v) (inside : k < landing e / 512) :
    (if k = 0 then 750 else 768) ≤ (stock (touched (trace σ a n))).count k := by
  let S := touched (trace σ a n)
  have go (r m : Nat) (le : r+2*m ≤ landing e) :
      3*m + above level (r+2*m) S ≤ above level r S := by
    induction m with
    | zero => simp
    | succ m ih =>
      have old := ih (by omega)
      have low : 3 ≤ layer S (r+2*m) + layer S (r+2*m+1) :=
        (trip.bands _ (by omega)).2.2
      have := layer_split S (r+2*m)
      have := layer_split S (r+2*m+1)
      rw [show r+2*(m+1) = r+2*m+1+1 by omega]
      omega
  have := band_count S k
  change _ ≤ (stock S).count k
  split
  · subst k
    have := go 0 250 (by omega)
    simp at *
    omega
  · have h := go (512*k-12) 256 (by omega)
    rw [show 512*k-12+2*256 = 512*k+500 by omega] at h
    omega

/-- No assumption is imposed on a band with at most eleven events.
For denser bands only endpoint-marked sites may be used. -/
def DenseTest (es : List Event) (xs : List Cell) :=
  ∀ k ∈ charges es, 12 ≤ (charges es).count k →
    65 * (charges es).count k ≤ (stock xs).count k + 11

/-- The aggregate shortfall on dense bands only. Each such band
gets a fixed allowance of eleven before contributing any loss. -/
def unpaid (ds vs : List Nat) (k : Nat) :=
  if 12 ≤ ds.count k then 65*ds.count k - (vs.count k + 11) else 0

def loss (es : List Event) (xs : List Cell) :=
  let ds := charges es
  (ds.eraseDups.map (unpaid ds (stock xs))).sum

theorem loss_zero {es : List Event} {xs : List Cell} (ok : DenseTest es xs) :
    loss es xs = 0 := by
  have zero (bins : List Nat) (sub : bins ⊆ charges es) :
      (bins.map (unpaid (charges es) (stock xs))).sum = 0 := by
    induction bins with
    | nil => rfl
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),Nat.add_zero]
      unfold unpaid
      split
      · exact Nat.sub_eq_zero_of_le (ok k (sub (by simp)) (by assumption))
      · rfl
  exact zero _ (fun _ h => List.mem_eraseDups.mp h)

private theorem fee (ds vs known bins : List Nat) (top : Nat)
    (ok : ∀ k ∈ bins, 65*ds.count k ≤ vs.count k + 11 + unpaid ds known k + if k = top then 704 else 0)
    (nd : bins.Nodup) :
    missing 65 ds vs bins ≤ 11*bins.length + (bins.map (unpaid ds known)).sum + if top ∈ bins then 704 else 0 := by
  induction bins with
  | nil => simp [missing]
  | cons k bins ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have first := ok k (by simp)
    have tail := ih (fun x hx => ok x (List.mem_cons_of_mem k hx)) rest
    by_cases isTop : k = top
    · subst k
      simp [missing,no] at first tail ⊢
      omega
    · simp [missing,isTop,Ne.symm isTop] at first tail ⊢
      omega

private theorem largest (l : List Nat) (ne : l ≠ []) :
    ∃ m ∈ l, ∀ k ∈ l, k ≤ m := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases empty : l = []
    · exact ⟨x,by simp,by simp [empty]⟩
    obtain ⟨m,mem,high⟩ := ih empty
    exact ⟨max x m,by rcases Nat.le_total x m with h|h
                      · simp [Nat.max_eq_right h,mem]
                      · simp [Nat.max_eq_left h],
      fun k hk => by rcases List.mem_cons.mp hk with rfl|inRest
                     · omega
                     · have := high k inRest; omega⟩

/-- A counterexample must incur a quantitative shortage. The claim
is unconditional on actual touched sites. A subset gives the same
obstruction with potentially greater shortage. -/
theorem shortage (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (xs : List Cell) (clean : xs.Nodup)
    (sub : xs ⊆ touched (trace σ a n)) :
    let tr := trace σ a n
    let S := touched tr
    let start := (W σ a).symbols
    let es := chargedEvents start S ks tr
    S.length < 64*outside start S ks tr →
      S.length < 768*(715 + loss es xs) ∧ outside start S ks tr < 12*(715 + loss es xs) := by
  intro tr S start es bad
  have eq : es.length = outside start S ks tr := events_count σ a n S (distinct_keys _) ks
  have empty : es ≠ [] := by
    intro z
    rw [← eq,z] at bad
    simp at bad
  let ds := charges es
  let bins := ds.eraseDups
  have nd : bins.Nodup := distinct_keys ds
  have ne : ds ≠ [] := by simpa [ds,charges] using empty
  obtain ⟨top,used,high⟩ := largest ds ne
  obtain ⟨e,he,id⟩ := List.mem_map.mp used
  change landing e / 512 = top at id
  obtain ⟨u,g,v,trip⟩ := round_trip hb he
  have area : 3*landing e + 2 ≤ 2*S.length := trip.spread
  have bound : bins.length ≤ top+1 := by
    rw [← (show (List.range (top+1)).length = top+1 from List.length_range)]
    apply nd.length_le_of_subset
    exact fun k h => List.mem_range.mpr (Nat.lt_succ_of_le (high k (List.mem_eraseDups.mp h)))
  have cost (k : Nat) (mem : k ∈ bins) :
      65 * ds.count k ≤ (stock S).count k + 11 + unpaid ds (stock xs) k + if k = top then 704 else 0 := by
    have h := List.mem_eraseDups.mp mem
    by_cases many : 12 ≤ ds.count k
    · have pay : 65*ds.count k ≤ (stock xs).count k + 11 + unpaid ds (stock xs) k := by
        rw [unpaid,ite_eq_left many]; omega
      have count_le : (stock xs).count k ≤ (stock S).count k := band_subset clean sub k
      omega
    split
    · omega
    · have := high k h
      have enough : (if k = 0 then 750 else 768) ≤ (stock S).count k :=
        inner_band trip (by omega)
      split at enough <;> omega
  have total := budget 65 es S
  have lost : deficit 65 es S ≤ 11*bins.length + loss es xs + 704 :=
    Nat.le_trans (fee ds (stock S) (stock xs) bins top cost nd) (by
      change 11*bins.length + loss es xs + _ ≤ _
      split <;> omega)
  omega

theorem dense_obstruction (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let tr := trace σ a n
    let S := touched tr
    let start := (W σ a).symbols
    let ds := charges (chargedEvents start S ks tr)
    768*715 ≤ S.length → S.length < 64*outside start S ks tr →
      ∃ k ∈ ds, 12 ≤ ds.count k ∧ (stock S).count k + 11 < 65*ds.count k := by
  intro tr S start ds wide bad
  have low := (shortage σ hb a n ks S (distinct_keys _) (fun _ h => h) bad).1
  apply Classical.byContradiction
  intro none
  have ok : DenseTest (chargedEvents start S ks tr) S := by
    intro k m many
    exact Nat.le_of_not_lt fun lt => none ⟨k,m,many,lt⟩
  rw [loss_zero ok] at low
  exact Nat.not_lt.mpr wide low

/-- A failed quota in a large interval localises to a single dense
annulus. A bounded fee of eleven sites per occupied band and a single
outermost fringe are absorbed by the guaranteed round trip. -/
theorem dense_suffices (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (xs : List Cell) (clean : xs.Nodup)
    (seen : ∀ x ∈ xs, Visible (snap σ a) (snap σ (a+n)) x) :
    let tr := trace σ a n
    let S := touched tr
    let start := (W σ a).symbols
    let es := chargedEvents start S ks tr
    768*715 ≤ S.length → DenseTest es xs → 64*outside start S ks tr ≤ S.length := by
  intro tr S start es big ok
  apply Nat.le_of_not_lt
  intro bad
  have h := (shortage σ hb a n ks xs clean (fun _ m => visible_touched (seen _ m)) bad).1
  rw [loss_zero ok] at h
  exact Nat.not_lt.mpr big h

/-- Uniform thresholds for either late discoveries or long gaps. The
remaining hypothesis is local and concerns only high-demand bands. -/
theorem eventual_dense :
    ∃ M, ∀ a n (ks : List LineKey), Fresh blank a →
      (M < openingArea blank a ∨ durationLimit (768*715) < n) →
      let tr := trace blank (a+1) n
      let S := touched tr
      let start := (W blank (a+1)).symbols
      let es := chargedEvents start S ks tr
      (∃ xs : List Cell, xs.Nodup ∧
        (∀ x ∈ xs, Visible (snap blank (a+1)) (snap blank (a+1+n)) x) ∧ DenseTest es xs) →
      64*outside start S ks tr ≤ S.length := by
  obtain ⟨M,large⟩ := positive_spread blank blank_blockAligned (768*715)
  refine ⟨M,?_⟩
  intro a n ks fresh late tr S start es support
  obtain ⟨xs,clean,seen,ok⟩ := support
  by_cases zero : outside start S ks tr = 0
  · simp [zero]
  refine dense_suffices blank blank_blockAligned (a+1) n ks xs clean seen ?_ ok
  rcases late with wide|long
  · exact large a n ks fresh wide (Nat.pos_of_ne_zero zero)
  · exact Nat.le_of_lt (duration_spread blank (a+1) n _ long)

/-- A uniform bound on the sum of local shortages is sufficient.
No fixed upper bound on the number of charges or on the number
of occupied bands enters the reduction. Use the actual lines of
the opening footprint and the full departure support. -/
theorem eventual_allowance (C : Nat) :
    ∃ M, ∀ a n, Fresh blank a →
      (M < openingArea blank a ∨ durationLimit (768*(715+C)) < n) →
      let tr := trace blank (a+1) n
      let S := touched tr
      let start := (W blank (a+1)).symbols
      let ks := otherLines (footprintLines (touched (trace blank 0 (a+1))))
      let es := chargedEvents start S ks tr
      loss es S ≤ C → 64*outside start S ks tr ≤ S.length := by
  obtain ⟨M,large⟩ := positive_spread blank blank_blockAligned (768*(715+C))
  refine ⟨M,?_⟩
  intro a n fresh late tr S start ks es le
  apply Nat.le_of_not_lt
  intro bad
  have small : S.length < 768*(715+loss es S) :=
    (shortage blank blank_blockAligned (a+1) n ks S (distinct_keys _) (fun _ h => h) bad).1
  have wide : 768*(715+C) ≤ S.length := by
    rcases late with l|h
    · exact large a n ks fresh l (show 0 < outside start S ks tr by omega)
    · exact Nat.le_of_lt (duration_spread blank (a+1) n _ h)
  omega

/-- Plug the local condition into the earlier distance theorem. The
other three hypotheses of that theorem remain separate. -/
theorem budget_of_dense (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (L : List Cell) (inside : ∀ j < n, (W σ (a+j)).cell ∈ L)
    (xs : List Cell) (clean : xs.Nodup)
    (seen : ∀ x ∈ xs, Visible (snap σ a) (snap σ (a+n)) x) :
    let tr := trace σ a n
    let S := touched tr
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let r := lapIndex σ hb (a+n) - lapIndex σ hb a
    let u := L.length-S.length
    0 ≤ tailSum start S ks tr + 2*held start S ks tr →
    S.length ≤ 4*u →
    4*((centralCount tr : Int) + radius (W σ a).cell + r) ≤ 7*(u : Int) →
    768*715 ≤ S.length →
    DenseTest (chargedEvents start S ks tr) xs →
    gateBudget r ((exits gate tr).count .south) + spill start S ks tr ≤ u := by
  intro tr S start ks r u finish small centre wide test
  exact budget_of_sparse_outward σ a n L S inside r _ finish small
    (dense_suffices σ hb a n ks xs clean seen wide test) centre

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

import TurmiteLean.Parity.CentralThreshold

/-! A central-band bound computed entirely from raw pair scores.
Each strictly increasing run of charged heights uses one integer per
charge. Restarting at a weakly lower height needs a fresh drawdown. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

private def fromEnd {α : Type} (init : α) (step : α → List Event → Event → α) :
    List Event → α
  | [] => init
  | e::es => step (fromEnd init step es) es.reverse e

def history {α : Type} (init : α) (step : α → List Event → Event → α) (p : List Event) :=
  fromEnd init step p.reverse

theorem history_step {α : Type} (init : α) (step : α → List Event → Event → α)
    (p : List Event) (e : Event) :
    history init step (p++[e]) = step (history init step p) p e := by
  simp [history,fromEnd]

/-- The low is global. The high is restarted when the score falls
strictly more than 2b below it. Only upward steps at central landings
enter the two maxima. No clipping or charges enter these definitions. -/
structure Swing where
  low : Int := 0
  peak : Int := 0
  falls : Nat := 0
  height : Nat := 0
  recovery : Nat := 0

def gain (b : Nat) (lo y : Int) := (y - lo - 2*(b:Int)).toNat
def room (b : Nat) (lo y : Int) := max (y - b).toNat (gain b lo y)

def Swing.next (r : Swing) (b : Nat) (y : Int) (take : Bool) : Swing :=
  let fall := y + 2*(b:Int) < r.peak
  { low := min r.low y
    peak := if fall then y else max r.peak y
    falls := r.falls + if fall then 1 else 0
    height := if take then max r.height (room b r.low y) else r.height
    recovery := if take then max r.recovery (gain b r.low y) else r.recovery }

def Swing.bound (r : Swing) := r.height + r.falls*r.recovery

variable (start : SymbolField) (S : List Cell) (k : LineKey)

local notation "F" => Peak.score start S k
local notation "B" => tolerance S k

def swing (p : List Event) :=
  history ({} : Swing) (fun r u e =>
    r.next B (F (u++[e])) (decide (landing e < 512 ∧ F u < F (u++[e])))) p

local notation "R" => swing start S k

private theorem advance (p : List Event) (e : Event) :
    R (p++[e]) = (R p).next B (F (p++[e]))
      (decide (landing e < 512 ∧ F p < F (p++[e]))) := by
  rw [swing,history_step]; rfl

private theorem contains (p : List Event) :
    (R p).low ≤ F p ∧ F p ≤ (R p).peak ∧ (R p).peak ≤ F p + 2*(B:Int) := by
  rw [← List.reverse_reverse p]
  cases p.reverse with
  | nil => rw [List.reverse_nil,Peak.score_nil]; change (0:Int) ≤ 0 ∧ (0:Int) ≤ 0 ∧ (0:Int) ≤ 0 + 2*(B:Int); omega
  | cons e es =>
    rw [List.reverse_cons,advance]
    dsimp only [Swing.next]
    split <;> omega

theorem progress (p t : List Event) :
    (R (p++t)).low ≤ (R p).low ∧ (R p).height ≤ (R (p++t)).height ∧
    (R p).recovery ≤ (R (p++t)).recovery ∧ (R p).falls ≤ (R (p++t)).falls ∧
    ((R p).falls < (R (p++t)).falls ∨ (R p).peak ≤ (R (p++t)).peak) := by
  induction t generalizing p with
  | nil => simp
  | cons e es ih =>
    have next := ih (p++[e])
    rw [List.append_assoc,List.singleton_append,advance] at next
    dsimp only [Swing.next] at next
    split at next <;> split at next <;> omega

/-- If there is a barrier in the past, the intervening dip consumes
a fresh drawdown and the new height has positive recovery gain. -/
theorem barrier_cost (p t : List Event) (e : Event)
    (hit : charged start S k (p++t) e = true)
    (weak : F ((p++t)++[e]) ≤ F p) :
    (R p).falls < (R (p++t)).falls ∧
    0 < gain B (R (p++t)).low (F ((p++t)++[e])) := by
  have ok : B < critical start S k (p++t) e := by
    rw [charged_iff] at hit
    unfold tolerance
    omega
  obtain ⟨u,v,rfl,low⟩ := dip_after _ B _ p t (Peak.score_nil start S k) weak ok
  have now := contains start S k (p++u)
  have thenPeak := (contains start S k p).2
  have step := (progress start S k p u).2.2.2.2
  have tail := progress start S k (p++u) v
  rw [List.append_assoc] at tail
  unfold gain
  omega

theorem eligible (p : List Event) (e : Event)
    (hit : charged start S k p e = true) (near : landing e < 512) :
    0 < room B (R p).low (F (p++[e])) ∧
    room B (R p).low (F (p++[e])) ≤ (R (p++[e])).height ∧
    gain B (R p).low (F (p++[e])) ≤ (R (p++[e])).recovery := by
  have ok : B < critical start S k p e := by
    rw [charged_iff] at hit
    unfold tolerance
    omega
  have up : F p < F (p++[e]) := by
    rw [← List.reverse_reverse p] at ok ⊢
    generalize p.reverse = xs at ok ⊢
    cases xs with
    | nil =>
      rw [List.reverse_nil,Peak.score_nil]
      change B < (F ([] ++ [e])).toNat at ok
      omega
    | cons d ds =>
      rw [List.reverse_cons,critical,threshold_step] at ok
      rw [List.reverse_cons]
      split at ok <;> omega
  rw [advance]
  simp only [Swing.next,near,up,and_self,decide_true,ite_true]
  rcases climb_or_dip F B _ p ok with high | ⟨u,v,rfl,low⟩
  · unfold room; omega
  · have mono := (progress start S k u v).1
    have bottom := (contains start S k u).1
    unfold room gain
    omega

/-- Keep only central charges in chronological order. The most recent
one is represented by its ending prefix. Ties count as restarts. -/
structure Runs where
  count : Nat := 0
  restarts : Nat := 0
  last : List Event := []

def runs (p : List Event) :=
  history ({} : Runs) (fun r u e =>
    if charged start S k u e ∧ landing e < 512 then
      ⟨r.count+1, r.restarts + if 0 < r.count ∧ F (u++[e]) ≤ F r.last then 1 else 0,
        u++[e]⟩
    else r) p

local notation "C" => runs start S k

private theorem take_step (p : List Event) (e : Event) :
    C (p++[e]) = if charged start S k p e ∧ landing e < 512 then
      ⟨(C p).count+1, (C p).restarts +
        if 0 < (C p).count ∧ F (p++[e]) ≤ F (C p).last then 1 else 0, p++[e]⟩
    else C p := by rw [runs,history_step]; rfl

private theorem marks_last (p t : List Event) (e : Event) :
    marks start S k p (t++[e]) =
      marks start S k p t ++ (if charged start S k (p++t) e then [e] else []) := by
  induction t generalizing p with
  | nil => simp [marks]
  | cons d ds ih =>
    simp only [List.cons_append,marks,ih,List.append_assoc]
    split <;> rfl

theorem count_eq (p : List Event) :
    (C p).count = (charges (marks start S k [] p)).count 0 := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = xs
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.reverse_cons,take_step,marks_last,List.nil_append]
    have div : landing e / 512 = 0 ↔ landing e < 512 := by omega
    by_cases h : charged start S k es.reverse e = true <;>
      by_cases u : landing e < 512 <;>
      simp [charges,h,u,div,List.count_append,List.count_cons,ih] at *

/-- The last height still has to pay for the current strictly
increasing run. Only completed runs use their maximum allowance. -/
private def Valid (r : Runs) : Prop :=
  let q := r.last
  let a := R q
  (r.count = 0 → r.restarts = 0) ∧ r.restarts ≤ a.falls ∧
  r.count ≤ a.height + r.restarts*a.recovery ∧
  (r.count ≤ room B a.low (F q) ∨
    (0 < r.restarts ∧ 0 < gain B a.low (F q) ∧
     r.count ≤ a.height + (r.restarts-1)*a.recovery + gain B a.low (F q))) ∧
  ∀ b d : Nat, b+d = B → 0 < r.count →
    r.count + d + r.restarts*(2*d) ≤ spent start S k b q

private theorem valid_step (r : Runs) (p : List Event) (e : Event)
    (old : Valid start S k r) (past : ∃ t, r.last++t = p)
    (hit : charged start S k p e = true) (near : landing e < 512) :
    Valid start S k
      ⟨r.count+1,r.restarts + if 0 < r.count ∧ F (p++[e]) ≤ F r.last then 1 else 0,p++[e]⟩ := by
  obtain ⟨t,rfl⟩ := past
  let q := r.last
  let u := q++t
  let v := u++[e]
  let j := r.restarts + if 0 < r.count ∧ F v ≤ F q then 1 else 0
  obtain ⟨empty,nj,bound,run,price⟩ := old
  obtain ⟨pos,ht,recov⟩ := eligible start S k u e hit near
  have prev := progress start S k q t
  have more := progress start S k u [e]
  have hit' : B < critical start S k u e := by
    rw [charged_iff] at hit
    unfold tolerance u q
    omega
  have mono : (R v).low = (R u).low := by
    have inc : F u < F v := by
      apply Int.lt_of_not_ge
      intro bad
      have bad' := barrier_cost start S k u [] e (by simpa using hit) (by simpa [v] using bad)
      simp at bad'
    have l := (contains start S k u).1
    unfold v at inc ⊢
    rw [advance]
    dsimp only [Swing.next]
    omega
  refine ⟨by simp,?_⟩
  change j ≤ (R v).falls ∧ r.count+1 ≤ (R v).height + j*(R v).recovery ∧
    (r.count+1 ≤ room B (R v).low (F v) ∨
      (0 < j ∧ 0 < gain B (R v).low (F v) ∧
       r.count+1 ≤ (R v).height + (j-1)*(R v).recovery + gain B (R v).low (F v))) ∧
    ∀ b d : Nat, b+d = B → 0 < r.count+1 →
      r.count+1+d+j*(2*d) ≤ spent start S k b v
  rw [mono]
  have inc := Nat.mul_le_mul_left r.restarts (Nat.le_trans prev.2.2.1 more.2.2.1)
  have oldle : r.count ≤ (R v).height + r.restarts*(R v).recovery :=
    Nat.le_trans bound (Nat.add_le_add (Nat.le_trans prev.2.1 more.2.1) inc)
  by_cases newRun : 0 < r.count ∧ F v ≤ F q
  · have eq : j = r.restarts+1 := by simp [j,newRun]
    rw [eq,Nat.add_sub_cancel,Nat.succ_mul]
    have restart := barrier_cost start S k q t e hit newRun.2
    dsimp only [u,v,q] at *
    refine ⟨by omega,by omega,Or.inr ⟨by omega,by omega,by omega⟩,?_⟩
    intro b d sum _
    have last := price b d sum newRun.1
    have pay := reset_cost start S k b d r.last t e (by rwa [sum]) newRun.2
    rw [Nat.succ_mul]
    omega
  have eq : j = r.restarts := by simp [j,newRun]
  rw [eq]
  have next : r.count+1 ≤ room B (R u).low (F v) ∨
      (0 < r.restarts ∧ 0 < gain B (R u).low (F v) ∧
        r.count+1 ≤ (R v).height + (r.restarts-1)*(R v).recovery + gain B (R u).low (F v)) := by
    have carry := Nat.mul_le_mul_left (r.restarts-1) (Nat.le_trans prev.2.2.1 more.2.2.1)
    dsimp only [u,v,q,room,gain] at *
    omega
  refine ⟨Nat.le_trans nj (Nat.le_trans prev.2.2.2.1 more.2.2.2.1),?_,next,?_⟩
  · rcases next with h | ⟨jpos,_,h⟩
    · exact Nat.le_trans (Nat.le_trans h ht) (Nat.le_add_right _ _)
    · have mul : r.restarts*(R v).recovery =
          (r.restarts-1)*(R v).recovery + (R v).recovery := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel jpos]
      rw [mul]
      unfold v at *
      omega
  · intro b d sum _
    by_cases yes : 0 < r.count
    · have last := price b d sum yes
      have rising := spent_mono start S k b q t
      have paid : spent start S k b u < spent start S k b v :=
        (event_iff start S k b u e).mpr (by omega)
      unfold u q at *
      omega
    · have fst := first_cost start S k b d u e (by rwa [sum])
      have zero : r.restarts = 0 := by
        have no : r.count = 0 := by omega
        exact empty no
      rw [zero,Nat.zero_mul]
      unfold v
      omega

private theorem valid (p : List Event) :
    Valid start S k (C p) ∧ ∃ t, (C p).last ++ t = p := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = xs
  induction xs with
  | nil =>
    change Valid start S k ({} : Runs) ∧ ∃ t : List Event, [] ++ t = []
    exact ⟨⟨fun _ => rfl, Nat.zero_le _,Nat.zero_le _,Or.inl (Nat.zero_le _),
      fun _ _ _ h => False.elim (Nat.lt_irrefl _ h)⟩,[],rfl⟩
  | cons e es ih =>
    rw [List.reverse_cons,take_step]
    split
    next yes =>
      exact ⟨valid_step start S k _ _ _ ih.1 ih.2 yes.1 yes.2,[],List.append_nil _⟩
    next =>
      obtain ⟨h,t,eq⟩ := ih
      exact ⟨h,t++[e],by rw [← List.append_assoc,eq]⟩

/-- With N non-increasing transitions in the subsequence of central
charges and J greedy raw drawdowns, N ≤ J and D ≤ H + N K. -/
theorem line_budget (p : List Event) :
    (C p).restarts ≤ (R p).falls ∧
    (C p).count ≤ (R p).height + (C p).restarts*(R p).recovery := by
  obtain ⟨⟨_,falls,cost,_,_⟩,t,eq⟩ := valid start S k p
  have mono := progress start S k (C p).last t
  rw [eq] at mono
  exact ⟨Nat.le_trans falls mono.2.2.2.1,
    Nat.le_trans cost (Nat.add_le_add mono.2.1 (Nat.mul_le_mul_left _ mono.2.2.1))⟩

/-- At any narrower fixed tolerance b, the original line has spent
at least D + d(1+2N) outward units if D is positive and b+d=B. -/
theorem widening (p : List Event) (b d : Nat) (sum : b+d = B) (hit : 0 < (C p).count) :
    (C p).count + d + (C p).restarts*(2*d) ≤ spent start S k b p := by
  obtain ⟨⟨_,_,_,_,price⟩,t,eq⟩ := valid start S k p
  have mono := spent_mono start S k b (C p).last t
  rw [eq] at mono
  exact Nat.le_trans (price b d sum hit) mono

def envelope (ks : List LineKey) (t : List Event) :=
  (ks.map fun i => (swing start S i t).bound).sum

/-- All central charges, counted with their actual multiplicities,
are bounded by raw upward opportunities and raw drawdowns alone. -/
theorem central_le (ks : List LineKey) (t : List Event) :
    (charges (chargedEvents start S ks t)).count 0 ≤ envelope start S ks t := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have l := line_budget start S i t
    have cost : (charges (marks start S i [] t)).count 0 ≤ (swing start S i t).bound := by
      rw [← count_eq]
      exact Nat.le_trans l.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ l.1) _)
    simp only [envelope,charges,chargedEvents,List.flatMap_cons,List.map_append,
      List.count_append,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add cost ih

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

import TurmiteLean.Parity.CentralExpansion

/-! Compare the running sum of initial heights with the heights
simultaneously supported by the scores. Every new unit forms ordered
pairs with earlier units, either still present or already lost. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

variable (start : SymbolField) (S : List Cell)

def U (ks : List LineKey) (p : List Event) :=
  (ks.map fun k => (swing start S k p).height).sum

/-- Part of the recorded height the raw score still supports. An
exterior move may restore old height but cannot set a central record. -/
def present (k : LineKey) (p : List Event) :=
  let r := swing start S k p
  min r.height (room (tolerance S k) r.low (Peak.score start S k p))

def live (ks : List LineKey) (p : List Event) :=
  (ks.map fun k => present start S k p).sum

def lost (k : LineKey) (p : List Event) :=
  (swing start S k p).height - present start S k p

def faded (ks : List LineKey) (p : List Event) :=
  (ks.map fun k => lost start S k p).sum

theorem split_total (ks : List LineKey) (p : List Event) :
    U start S ks p = live start S ks p + faded start S ks p := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [U,live,faded,List.map_cons,List.sum_cons,lost,present] at *
    omega

theorem next_swing (k : LineKey) (p : List Event) (e : Event) :
    swing start S k (p++[e]) =
      (swing start S k p).next (tolerance S k) (Peak.score start S k (p++[e]))
        (decide (landing e < 512 ∧ Peak.score start S k p < Peak.score start S k (p++[e]))) := by
  rw [swing,history_step]; rfl

theorem record_live (k : LineKey) (p : List Event) (e : Event) :
    let a := swing start S k p
    let b := swing start S k (p++[e])
    a.height < b.height → present start S k (p++[e]) = b.height := by
  simp only [present,next_swing,Swing.next,room,gain]
  split <;> omega

theorem step_total (ks : List LineKey) (p : List Event) (e : Event) :
    let v := p++[e]
    U start S ks p ≤ U start S ks v ∧
    U start S ks v ≤ U start S ks p + live start S ks v := by
  induction ks with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons k ks ih =>
    have mono := (progress start S k p [e]).2.1
    have paid := record_live start S k p e
    simp only [U,live,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- For a batch of d new records, count the diagonal and both orders
of each new pair. The live count at arrival already includes d. -/
def account (ks : List LineKey) (p : List Event) : Nat × Nat :=
  history (0,0) (fun z t e =>
    let v := t++[e]
    let d := U start S ks v - U start S ks t
    (z.1 + d*(2*live start S ks v - d), z.2 + 2*d*faded start S ks v)) p

private theorem add_square (u d a b : Nat) (paid : d ≤ a) (eq : u+d = a+b) :
    (a+b)*(a+b) = u*u + d*(2*a-d) + 2*d*b := by
  have h : 2*a-d + 2*b = u+(u+d) := by omega
  have aux : (u+d)*(u+d) = u*u + d*(u+(u+d)) := by
    rw [Nat.add_mul,Nat.mul_add u u d,Nat.mul_add d u (u+d),Nat.mul_comm u d,
      Nat.add_assoc]
  rw [← eq,aux,← h,Nat.mul_add d (2*a-d),Nat.mul_left_comm d 2,← Nat.add_assoc,
    Nat.mul_assoc 2 d b]

/-- Exact quadratic decomposition, including jumps of more than one
unit at a central step after an exterior climb. -/
theorem square (ks : List LineKey) (p : List Event) :
    let bill := account start S ks p
    U start S ks p * U start S ks p = bill.1 + bill.2 := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = xs
  induction xs with
  | nil =>
    have empty : U start S ks [] = 0 := by
      unfold U
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        rw [List.map_cons,List.sum_cons,ih]
        exact Nat.zero_add _
    rw [List.reverse_nil,empty]
    rfl
  | cons e es ih =>
    rw [List.reverse_cons]
    let p := es.reverse
    let v := p++[e]
    let d := U start S ks v - U start S ks p
    have inc := step_total start S ks p e
    have cost := split_total start S ks v
    have pay : d ≤ live start S ks v := by unfold d v; omega
    have step := add_square (U start S ks p) d _ _ pay
      ((Nat.add_sub_of_le inc.1).trans cost)
    dsimp only [account] at ih ⊢
    rw [history_step]
    dsimp only [p,v,d] at step cost
    dsimp only
    rw [← cost,ih] at step
    omega

/-- Effective lower threshold for a positive height at this clock.
Every new low can only lower the price. -/
def price (k : LineKey) (p : List Event) : Int :=
  let b : Int := tolerance S k
  min b ((swing start S k p).low + 2*b)

def available (k : LineKey) (p : List Event) :=
  (Peak.score start S k p - price start S k p).toNat

theorem available_eq (k : LineKey) (p : List Event) :
    available start S k p =
      room (tolerance S k) (swing start S k p).low (Peak.score start S k p) := by
  dsimp only [available,price,room,gain]
  omega

theorem cheaper (k : LineKey) (p t : List Event) :
    price start S k (p++t) ≤ price start S k p := by
  have := (progress start S k p t).1
  dsimp only [price]
  omega

theorem last_record (k : LineKey) (p : List Event)
    (active : 0 < (swing start S k p).height) :
    ∃ u t e, (u++[e])++t = p ∧ landing e < 512 ∧
      Peak.score start S k u < Peak.score start S k (u++[e]) ∧
      (swing start S k u).height < (swing start S k p).height ∧
      (swing start S k (u++[e])).height = (swing start S k p).height ∧
      Peak.score start S k (u++[e]) =
        price start S k (u++[e]) + ((swing start S k p).height : Int) := by
  rw [← List.reverse_reverse p] at active ⊢
  generalize p.reverse = xs at active ⊢
  induction xs with
  | nil => exact False.elim (Nat.lt_irrefl 0 active)
  | cons e es ih =>
    rw [List.reverse_cons] at active ⊢
    by_cases eq : (swing start S k es.reverse).height =
        (swing start S k (es.reverse++[e])).height
    · obtain ⟨u,t,d,id,near,up,lt,he,h⟩ := ih (by omega)
      rw [← eq]
      exact ⟨u,t++[e],d,by rw [← List.append_assoc,id],near,up,lt,he,h⟩
    refine ⟨es.reverse,[],e,List.append_nil _,?_⟩
    rw [next_swing] at eq active ⊢
    simp only [Swing.next,decide_eq_true_eq] at eq active ⊢
    split at eq
    next test =>
      have low : (swing start S k es.reverse).low ≤ Peak.score start S k es.reverse := by
        rw [← List.reverse_reverse es.reverse]
        cases es.reverse.reverse with
        | nil => rw [List.reverse_nil,Peak.score_nil]; exact Int.le_refl _
        | cons x xs =>
          rw [List.reverse_cons,next_swing]
          dsimp only [Swing.next]
          omega
      rw [ite_eq_left test] at active ⊢
      refine ⟨test.1,test.2,by omega,trivial,?_⟩
      dsimp only [price]
      rw [next_swing]
      dsimp only [Swing.next,room,gain] at *
      omega
    next => exact False.elim (eq rfl)

/-- Exact missing height at the later clock. A later fall in the
threshold offsets part of the reverse score change. -/
theorem withdrawal (k : LineKey) (u t : List Event)
    (peak : Peak.score start S k u =
      price start S k u + ((swing start S k (u++t)).height : Int)) :
    lost start S k (u++t) =
      min (swing start S k (u++t)).height
        (Peak.score start S k u - Peak.score start S k (u++t) -
          (price start S k u - price start S k (u++t))).toNat := by
  simp only [lost,present,← available_eq,available]
  omega

def drawdown (k : LineKey) (p : List Event) :=
  min (swing start S k p).height
    (Peak.high start S k p - Peak.score start S k p).toNat

theorem lost_le (k : LineKey) (p : List Event) :
    lost start S k p ≤ drawdown start S k p := by
  by_cases pos : 0 < (swing start S k p).height
  · obtain ⟨u,t,e,rfl,_,_,_,_,peak⟩ := last_record start S k p pos
    have le := Peak.top start S k (u++[e]) t
    have dec := cheaper start S k (u++[e]) t
    rw [withdrawal start S k (u++[e]) t peak,drawdown]
    omega
  · unfold lost drawdown; omega

def gross (ks : List LineKey) (p : List Event) :=
  (ks.map fun k => available start S k p).sum

def reverseLoad (ks : List LineKey) (p : List Event) :=
  (ks.map fun k => drawdown start S k p).sum

theorem widen (ks : List LineKey) (p : List Event) :
    live start S ks p ≤ gross start S ks p ∧ faded start S ks p ≤ reverseLoad start S ks p := by
  induction ks with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons k ks ih =>
    have bound := lost_le start S k p
    simp only [live,gross,faded,reverseLoad,List.map_cons,List.sum_cons,present,
      available_eq] at ih ⊢
    omega

/-- Independently overestimate the two bills. This allows raw rises
at exterior steps and the largest drop from any past score. -/
def rawAccount (ks : List LineKey) (p : List Event) : Nat × Nat :=
  history (0,0) (fun z t e =>
    let v := t++[e]
    let d := U start S ks v - U start S ks t
    (z.1 + d*(2*gross start S ks v - d), z.2 + 2*d*reverseLoad start S ks v)) p

theorem raw_bound (ks : List LineKey) (p : List Event) :
    let bill := account start S ks p
    let raw := rawAccount start S ks p
    bill.1 ≤ raw.1 ∧ bill.2 ≤ raw.2 := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = xs
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons e es ih =>
    rw [List.reverse_cons]
    dsimp only [rawAccount,account] at ih ⊢
    rw [history_step,history_step]
    have h := widen start S ks (es.reverse++[e])
    exact ⟨Nat.add_le_add ih.1 (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left 2 h.1) _)),Nat.add_le_add ih.2 (Nat.mul_le_mul_left _ h.2)⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

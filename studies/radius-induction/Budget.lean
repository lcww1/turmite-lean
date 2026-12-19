import Renew

/-! An average bound on a periodic sequence implies all prefix budgets
at one rotation. Use natural-number products throughout. -/
namespace TurmiteLean.Highways.Radius
open Memory

def total (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f i n + f (i+n)

theorem total_add (f : Nat → Nat) (i m n : Nat) :
    total f i (m+n) = total f i m + total f (i+m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc, Nat.add_assoc]

def PeriodicCost (f : Nat → Nat) (D : Nat) : Prop :=
  ∀ i, f (i+D)=f i

variable {f : Nat → Nat} {D L K : Nat}

theorem total_period (per : PeriodicCost f D) (i n : Nat) :
    total f (i+D) n = total f i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih, show i+D+n=i+n+D by omega, per]

private theorem maximum (g : Nat → Int) (n : Nat) (hn : 0<n) :
    ∃ i, i<n ∧ ∀ j, j<n → g j≤g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact ⟨0,by omega,fun j h => by rw [show j=0 by omega]; exact Int.le_refl _⟩
    obtain ⟨i,h,l⟩ := ih (by omega)
    by_cases b : g i ≤ g n
    · refine ⟨n,by omega,?_⟩
      intro j u
      by_cases r : j=n
      · rw [r];exact Int.le_refl _
      exact Int.le_trans (l j (by omega)) b
    · refine ⟨i,by omega,?_⟩
      intro j u
      by_cases r : j=n
      · rw [r];omega
      exact l j (by omega)

theorem mean_rotation (per : PeriodicCost f D) (hd : 0<D) :
    ∃ i, i<D ∧ ∀ n, D * total f i n ≤ n * total f 0 D := by
  let g := fun j => ((D * total f 0 j : Nat) : Int) - ((j * total f 0 D : Nat) : Int)
  have cycle (j : Nat) : g (j+D)=g j := by
    unfold g
    rw [Nat.add_comm j D, total_add, Nat.zero_add,
      show total f D j=total f 0 j by simpa using total_period per 0 j,
      Nat.mul_add,Nat.add_mul]
    omega
  obtain ⟨i,h,hi⟩ := maximum g D hd
  have bound (j : Nat) : g j≤g i := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases u : j<D
      · exact hi j u
      have := ih (j-D) (by omega)
      rwa [← cycle, Nat.sub_add_cancel (by omega)] at this
  refine ⟨i,h,fun n => ?_⟩
  have x := bound (i+n)
  unfold g at x
  rw [total_add, Nat.zero_add, Nat.mul_add, Nat.add_mul] at x
  omega

/-- At every rotation, some initial block of at most L gaps is over budget. -/
def Pressure (f : Nat → Nat) (K L : Nat) :=
  ∀ i, ∃ n, 0<n ∧ n≤L ∧ K*n < total f i n

theorem period_rate (per : PeriodicCost f D) (hd : 0<D)
    (pressure : Pressure f K L) :
    (K*L+1)*D ≤ L*total f 0 D := by
  obtain ⟨i,_,budget⟩ := mean_rotation per hd
  obtain ⟨n,hn,hl,over⟩ := pressure i
  have e := Nat.le_trans (Nat.mul_le_mul_left D over) (budget n)
  apply Nat.le_of_mul_le_mul_left _ hn
  have le := Nat.mul_le_mul_left L e
  have u := Nat.mul_le_mul_right D hl
  rw [Nat.mul_succ, Nat.mul_add] at le
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  rw [show n*(K*L*D)=L*(D*(K*n)) by ac_rfl,
      show n*(L*total f 0 D)=L*(n*total f 0 D) by ac_rfl]
  exact Nat.le_trans (Nat.add_le_add_left u _) le

theorem block_balance (w : Word) (s : State) (xs : List Cell)
    (t : Nat → Nat) (inc : ∀ i, t i≤t (i+1)) (n : Nat) :
    stock w s xs (t n) + total (fun j => spent w s xs (t j) (t (j+1))) 0 n =
    stock w s xs (t 0) + total (fun j => supplied w s xs (t j) (t (j+1))) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := balance w s xs (inc n)
    simp only [total,Nat.zero_add]
    omega


/-- A finite list can cover the sites for one whole period. The
periodic extension of the cost is supplied separately: no fixed box
is assumed to contain an infinite translating path. -/
theorem period_replacement (w : Word) (s : State) (xs : List Cell)
    (t : Nat → Nat) (inc : ∀ i, t i≤t (i+1))
    (per : PeriodicCost f D) (hd : 0<D) (pressure : Pressure f K L)
    (cost : ∀ i, i<D → f i = spent w s xs (t i) (t (i+1)))
    (same : stock w s xs (t D)=stock w s xs (t 0)) :
    (K*L+1)*D ≤ L*total (fun i => supplied w s xs (t i) (t (i+1))) 0 D := by
  have eq (n : Nat) (le : n≤D) :
      total f 0 n = total (fun i => spent w s xs (t i) (t (i+1))) 0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,total,ih (by omega),Nat.zero_add,cost n le]
  have e := block_balance w s xs t inc D
  rw [same, ←eq D (by omega)] at e
  rw [←Nat.add_left_cancel e]
  exact period_rate per hd pressure


/-- Only a finite horizon of pressure is needed. Choose consecutive
over-budget blocks without making any periodicity assumption. -/
theorem stack_excess (hl : 0<L) (r : Nat)
    (blocks : ∀ i, i < r*L → ∃ n, 0<n ∧ n≤L ∧ K*n < total f i n) :
    ∃ m, m≤r*L ∧ K*m + r ≤ total f 0 m := by
  induction r with
  | zero => exact ⟨0, by simp, by simp [total]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at blocks ⊢
    obtain ⟨i,le,overspent⟩ := ih (fun j h => blocks j (by omega))
    obtain ⟨n,_,small,pay⟩ := blocks i (by omega)
    refine ⟨i+n,by omega,?_⟩
    rw [total_add,Nat.zero_add,Nat.mul_add]
    omega

theorem total_cap (n : Nat) (cap : ∀ i, i<n → f i ≤ K) :
    total f 0 n ≤ K*n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.zero_add,Nat.mul_succ]
    exact Nat.add_le_add (ih fun i e => cap i (by omega)) (cap n (by omega))

/-- A bounded initial surplus cannot fund repeated over-budget blocks.
Use a common list of cells covering just the finite horizon. -/
theorem frequent_replacement (w : Word) (s : State) (xs : List Cell)
    (t : Nat → Nat) (inc : ∀ i, t i≤t (i+1)) (r b : Nat) (hl : 0<L)
    (start : stock w s xs (t 0) ≤ b+r)
    (floor : ∀ i, i≤(r+1)*L → b ≤ stock w s xs (t i))
    (blocks : ∀ i, i < (r+1)*L → ∃ n, 0<n ∧ n≤L ∧
      K*n < total (fun j => spent w s xs (t j) (t (j+1))) i n) :
    ∃ i, i<(r+1)*L ∧ K < supplied w s xs (t i) (t (i+1)) := by
  obtain ⟨m,le,more⟩ := stack_excess hl (r+1) blocks
  apply Classical.byContradiction
  intro no
  have lim := total_cap (f:=fun j => supplied w s xs (t j) (t (j+1))) (K:=K) m
    (fun i u => Nat.le_of_not_gt fun p => no ⟨i,by omega,p⟩)
  have := floor m le
  have := block_balance w s xs t inc m
  omega


theorem spent_subadd {w : Word} {s : State} {a b c : Nat} {xs : List Cell}
    (le : a≤b) : spent w s xs a c ≤ spent w s xs a b + spent w s xs b c := by
  classical
  have split (z : Cell) (r : Used w s a c z) : Used w s a b z ∨ Used w s b c z := by
    by_cases visit : Hit w s a b z
    · exact .inl ⟨r.1,visit⟩
    obtain ⟨old,i,l,h,e⟩ := r
    exact .inr ⟨(carry le visit).mp old,i,Nat.le_of_not_gt (fun u => visit ⟨i,l,u,e⟩),h,e⟩
  unfold spent
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rw [tally_cons,tally_cons,tally_cons]
    by_cases r : Used w s a c z
    · rcases split z r with h|h <;> simp only [h,r,↓reduceIte] <;> omega
    · simp only [r,↓reduceIte]; omega

/-- If every active site at the end has been written in the interval,
the interval's supply count equals the final stock. -/
theorem refill_count {w : Word} {s : State} {a b : Nat}
    (fresh : ∀ z, Reused w s b z → Made w s a b z) (xs : List Cell) :
    supplied w s xs a b = stock w s xs b := by
  have eq : Made w s a b = Reused w s b :=
    funext fun z => propext ⟨fun k => k.1, fresh z⟩
  unfold supplied stock
  rw [eq]

/-- If the first seven gaps all supply at most K sites then, after
this reset, at most 7*K active sites remain. -/
theorem reset_bound {w : Word} {s : State} {d : Side} {a b N : Nat} {h : Int}
    (q : Quiet w s 7 N) (lo : N≤a) (p : FinalCross w s d h a)
    (v : FinalCross w s d (h+7) b) (xs : List Cell)
    (t : Nat → Nat) (inc : ∀ i, t i≤t (i+1)) (start : t 0=a+1) (stop : t 7=b+1)
    (cap : ∀ i, i<7 → supplied w s xs (t i) (t (i+1)) ≤ K) :
    stock w s xs (t 7) ≤ K*7 := by
  have s7 := seven_turnover q lo p v
  have eq (z : Cell) : Used w s (a+1) (b+1) z ↔ Reused w s (a+1) z :=
    ⟨fun k => k.1,(s7 z).1⟩
  have e : spent w s xs (a+1) (b+1) = stock w s xs (a+1) := by
    unfold spent stock
    rw [show Used w s (a+1) (b+1) = Reused w s (a+1) from funext fun z => propext (eq z)]
  have all : ∀ i j, i≤j → t i≤t j := by
    intro i j l
    induction l with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (inc _)
  have sum (n : Nat) :
      spent w s xs (t 0) (t n) ≤ total (fun i => spent w s xs (t i) (t (i+1))) 0 n := by
    induction n with
    | zero =>
      have eq0 : Used w s (t 0) (t 0) = fun _ => False := by
        funext z
        apply propext
        constructor
        · rintro ⟨_,i,l,r,_⟩; omega
        · simp
      simp [spent,eq0,tally,total]
    | succ n ih =>
      have sub : spent w s xs (t 0) (t (n+1)) ≤
          spent w s xs (t 0) (t n) + spent w s xs (t n) (t (n+1)) := by
        apply spent_subadd (all 0 n (by omega))
      rw [total,Nat.zero_add]
      exact Nat.le_trans sub (Nat.add_le_add_right ih _)
  have upper := total_cap (f:=fun i => supplied w s xs (t i) (t (i+1))) (K:=K) 7 cap
  have ball := block_balance w s xs t inc 7
  have h7 := sum 7
  rw [start,stop,e] at h7
  rw [start,stop] at ball
  rw [stop]
  omega

end TurmiteLean.Highways.Radius

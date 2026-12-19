import Lifetime

/-! Decompose a contact block at an arbitrary cut. The numerical results
take the finite search bounds as hypotheses. They do not invoke a solver. -/
namespace TurmiteLean.Highways.Radius
open Memory

variable {w : Word} {s : State} {a b c d i j N : Nat} {z : Cell}

def Brief (w : Word) (s : State) (a b c : Nat) (z : Cell) :=
  Made w s a b z ∧ Hit w s b c z

/-- The next read occurs before c. The last departure and next read
are consecutive visits, even if there were other visits in the block. -/
theorem brief_iff : Brief w s a b c z ↔
    ∃ v j, a≤v ∧ v<b ∧ b≤j ∧ j<c ∧ pos w s v=z ∧ pos w s j=z ∧
      old w s j≠0 ∧ ¬Hit w s (v+1) j z := by
  constructor
  · rintro ⟨m,t,l,h,e⟩
    obtain ⟨v,j,r,k,p,f,g,q,u⟩ := made_iff.mp m
    have jt : j≤t := Nat.le_of_not_gt fun bad => u ⟨t,by omega,bad,e⟩
    exact ⟨v,j,r,k,p,by omega,f,g,q,u⟩
  · rintro ⟨v,j,r,k,p,h,f,g,q,u⟩
    exact ⟨made_iff.mpr ⟨v,j,r,k,p,f,g,q,u⟩,j,p,h,g⟩

theorem hit_split (l : a≤b) (h : b≤c) :
    Hit w s a c z ↔ Hit w s a b z ∨ Hit w s b c z := by
  constructor
  · rintro ⟨j,u,v,e⟩
    by_cases r : j<b
    · exact .inl ⟨j,u,r,e⟩
    · exact .inr ⟨j,by omega,v,e⟩
  · rintro (⟨j,u,v,e⟩|⟨j,u,v,e⟩) <;> exact ⟨j,by omega,by omega,e⟩

variable (w : Word) (s : State) (xs : List Cell)
noncomputable def briefCount (a b c : Nat) := tally (Brief w s a b c) xs

theorem block_split (l : a≤b) (h : b≤c) :
    spent w s xs a b + spent w s xs b c =
    spent w s xs a c + briefCount w s xs a b c := by
  classical
  unfold spent briefCount
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tally_cons,tally_cons,tally_cons,tally_cons]
    by_cases u : Hit w s a b x
    · simp only [Used,Brief,Made,hit_split l h,u,and_true,true_or]
      by_cases y : Reused w s b x ∧ Hit w s b c x <;> simp only [y,ite_false] <;> omega
    · simp only [Used,Brief,Made,hit_split l h,u,and_false,false_and,false_or,
        ite_false,carry l u]
      by_cases y : Reused w s b x ∧ Hit w s b c x <;> simp only [y,ite_false] <;> omega

theorem spent_stock : spent w s xs a c ≤ stock w s xs a := by
  classical
  unfold spent stock
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [tally_cons,tally_cons]
    apply Nat.add_le_add ih
    split
    next u => rw [ite_eq_left u.1]; omega
    next => omega

theorem brief_mono (l : c≤d) :
    briefCount w s xs a b c ≤ briefCount w s xs a b d := by
  classical
  unfold briefCount
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [tally_cons,tally_cons]
    apply Nat.add_le_add ih
    split
    next u =>
      obtain ⟨r,t,ll,h,e⟩ := u
      rw [ite_eq_left (show Brief w s a b d x from ⟨r,t,ll,by omega,e⟩)]; omega
    next => omega

/-- Sites still waiting after the block fit in the untouched stock. -/
theorem waiting_room (l : a≤b) (h : b≤c) :
    supplied w s xs a b + spent w s xs b c ≤
      stock w s xs b + briefCount w s xs a b c := by
  have := block_split w s xs l h
  have := balance w s xs l
  have := spent_stock (a:=a) (c:=c) w s xs
  omega

/-- The contact surplus on a four-gap block counts the three nested
deadlines for the successively produced supplies. -/
theorem four_split {e : Nat} (u : a≤b) (v : b≤c) (r : c≤d) (t : d≤e) :
    spent w s xs a b + spent w s xs b c + spent w s xs c d + spent w s xs d e =
    spent w s xs a e + briefCount w s xs a b e + briefCount w s xs b c e +
      briefCount w s xs c d e := by
  have := block_split (c:=e) w s xs u (by omega)
  have := block_split (c:=e) w s xs v (by omega)
  have := block_split w s xs r t
  omega

variable {w : Word} {s : State} {x : Int}

/-- When a supply outlives its allowance, the final entrance at the
deadline has occurred. The two preceding gaps have an intervening
peak followed by a return to the pre-entry column. -/
theorem late_marker (q : Quiet w s 7 N) (lo : N≤a)
    (u : FinalCross w s .east (x-2) a) (v : FinalCross w s .east (x-1) b)
    (t : FinalCross w s .east x c) (late : c<j)
    (deep : Reused w s (c+1) z) (far : x+5≤z.1) :
    (∃ i, a<i ∧ i<c ∧ x+5≤columnAt w s i) ∧
      columnAt w s c=x-1 ∧ ∀ k, j≤k → x≤columnAt w s k := by
  have bc := v.ordered t (by omega)
  have ab := u.ordered v (by omega)
  refine ⟨?_,t.nearSide,fun k l => t.stays k (by omega)⟩
  rcases two_intervals q lo u v t (by decide) deep (by simp only [axis];omega)
    with ⟨i,l,h,g,_⟩|⟨i,l,h,g,_⟩
  all_goals
    simp only [axis] at g
    exact ⟨i,by omega,by omega,by unfold columnAt;omega⟩

/-- If an incoming charge is read five columns ahead of its own
gap, its source was at most two gaps back. -/
theorem deep_short {m k : Int} (e : FutureFloor (columnAt w s) i m)
    (p : TripFloor (columnAt w s) i j x) (f : FutureFloor (columnAt w s) j k)
    (cross : m < k) (cap : columnAt w s j - x ≤ 7)
    (depth : 5 ≤ columnAt w s j - k) : k=m+1 ∨ k=m+2 := by
  have := join_floor e p f
  omega

/-- If offset-five contacts exist in every high gap, a low gap
forces a two-entrance contact in its successor. A one-entrance
contact would require a departure six columns into the low gap. -/
theorem after_low {m k : Int}
    (e : FutureFloor (columnAt w s) i m) (p : TripFloor (columnAt w s) i j x)
    (f : FutureFloor (columnAt w s) j k) (cross : m<k)
    (cap : columnAt w s j - x ≤ 7) (depth : 5 ≤ columnAt w s j - k)
    (same : pos w s i = pos w s j)
    (low : m=k-1 → columnAt w s i < m+6) :
    k=m+2 ∧ columnAt w s i=m+7 ∧ columnAt w s j=k+5 := by
  have eq : columnAt w s i = columnAt w s j := congrArg Prod.fst same
  have := join_floor e p f
  rcases deep_short e p f cross cap depth with h|h <;> omega

/-- Charge a high gap to a short read there and a low gap to an
exact two in its successor. Only the latter can be charged twice. -/
theorem weighted_short {H A B : Nat → Nat} {D : Nat}
    (period : B D=B 0)
    (peaks : ∀ i, i<D → 7≤H i ∨ 6≤H (i+1))
    (high : ∀ i, 6≤H i → 1≤A i+B i)
    (low : ∀ i, H i<6 → 6≤H (i+1) → 1≤B (i+1)) :
    D ≤ total A 0 D + 2*total B 0 D := by
  suffices D + B 0 ≤ total A 0 D + 2*total B 0 D + B D by omega
  clear period
  induction D with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i h => peaks i (by omega))
    have := peaks n (by omega)
    simp only [total,Nat.zero_add]
    by_cases h : 6≤H n
    · have := high n h
      omega
    · have := low n (by omega) (by omega)
      omega

theorem charge_limit {P D U Q W Z : Nat}
    (steps : P = 2*D + 4*W) (zeros : P+2*D ≤ 3*Z)
    (partition : U+Q+Z ≤ P) (cost : 32*D ≤ W+Q) :
    12*U + 398*D ≤ 11*P ∧ (P=82*D → U≤42*D) := by
  omega

/-- A gap with no next-gap replacement must consume at least twelve
sites. At minimum stock the next gap then consumes at most four. -/
theorem consecutive_one {c e p q : Nat} (room : c+e ≤ 16+p)
    (first : c≤11 → 1≤p) (second : e≤11 → 1≤q) : 1≤p+q := by
  omega

/-- Count adjacent pairs cyclically, also when D=1. -/
theorem sum_pairs {f : Nat → Nat} {D : Nat}
    (period : f D = f 0) (pair : ∀ i, i<D → 1≤f i+f (i+1)) :
    D ≤ 2*total f 0 D := by
  suffices D + f 0 ≤ 2*total f 0 D + f D by omega
  clear period
  induction D with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i h => pair i (by omega))
    have := pair n (by omega)
    simp only [total,Nat.zero_add]
    omega

/-- The only possible one-unit deficits are c=1 and c=3. Each is
followed by at least eleven contacts. At eleven or more contacts
the four-place waiting bound supplies the compensating unit. -/
def credit (c : Nat) : Nat := if 11≤c then 1 else 0

theorem two_credit {c e p n : Nat} (pos : 1≤c)
    (block : p+12 ≤ c+e)
    (nextThree : c=3 → 2≤p)
    (light : c≤2 → c≤n)
    (medium : 3≤c → c≤8 → c≤n+1)
    (large : 9≤c → c≤10 → 6≤n)
    (room : c≤n+4) :
    c + 2 + credit c ≤ 2*n + credit e := by
  unfold credit
  split <;> split <;> omega

theorem sum_credit {f g : Nat → Nat} {D : Nat} (per : f D=f 0)
    (localBound : ∀ i, i<D →
      f i + 2 + credit (f i) ≤ 2*g i + credit (f (i+1))) :
    total f 0 D + 2*D ≤ 2*total g 0 D := by
  suffices total f 0 D + 2*D + credit (f 0) ≤ 2*total g 0 D + credit (f D) by
    rw [per] at this
    omega
  clear per
  induction D with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i h => localBound i (by omega))
    have := localBound n (by omega)
    simp only [total,Nat.zero_add]
    omega

/-- At the minimum consumption rate, at least 31 per 13 columns
must last exactly two entrances. Higher rates change this bound. -/
theorem short_rates {D U A B : Nat} (rate : 92*D ≤ 13*U)
    (both : U + 2*D ≤ 2*(A+B)) (first : A + 12*D ≤ 2*U) :
    59*D ≤ 13*(A+B) ∧ 26*D ≤ 3*U + 2*B ∧
    (13*U = 92*D → 13*A ≤ 28*D ∧ 31*D ≤ 13*B) := by
  omega

theorem short_caps {D U A B C T : Nat}
    (two : A + 9*D + T ≤ 2*U)
    (three : 2*A + B + 12*D ≤ 3*U)
    (four : 3*A + 2*B + C + 13*D ≤ 4*U)
    (minimum : 13*U = 92*D) :
    13*A + 13*T ≤ 67*D ∧ 13*(2*A+B) ≤ 120*D ∧
    13*(3*A+2*B+C) ≤ 199*D := by
  omega

/-- Charge a cut with a larger stock to that cut only. Two adjacent
stock-16 cuts cannot both supply zero next-gap writes. -/
theorem stock_slack {a b c e p q : Nat}
    (room : c+e ≤ a+p)
    (first : a=16 → c≤11 → 1≤p)
    (second : b=16 → e≤11 → 1≤q) :
    1 ≤ (p + if a=16 then 0 else 1) + (q + if b=16 then 0 else 1) := by
  split <;> split <;> omega

/-- A lower bound on the depth of a charge in each high gap turns
into a frequency bound on short charges. Depth five allows two
entrances, depth four allows three. -/
theorem peak_pairs {H f : Nat → Nat} {D : Nat}
    (period : f D=f 0)
    (peaks : ∀ i, i<D → 7≤H i ∨ 6≤H (i+1))
    (localUse : ∀ i, 6≤H i → 1≤f i) :
    D ≤ 2*total f 0 D := by
  apply sum_pairs period
  intro i h
  rcases peaks i h with u|u
  · have := localUse i (by omega)
    omega
  · have := localUse _ u
    omega

theorem third_source {m k : Int}
    (e : FutureFloor (columnAt w s) i m)
    (p : TripFloor (columnAt w s) i j x) (f : FutureFloor (columnAt w s) j k)
    (cap : columnAt w s j - x ≤ 7) (depth : 4 ≤ columnAt w s j - k)
    (long : m+3 ≤ k) :
    k=m+3 ∧ columnAt w s j = m+7 ∧ x=m := by
  have := join_floor e p f
  omega

end TurmiteLean.Highways.Radius

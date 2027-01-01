import Core
namespace Nine

structure Visit where
  i : Nat
  r : Nat
  t : Nat
def zero : State := fun _ => ⟨0,0,0⟩
def rank (s : State) (i r : Nat) := if more (s i).t r then r+1 else 0

-- Reverse chronological order. The stored time is the pre-visit count.
-- There is no bound on the length of a history or on the length of a run.
inductive Reach : State → Nat → Nat → List Visit → Prop
  | initial : Reach zero 0 0 []
  | next {s r j h i} : Reach s r j h → i < 4 → (r = 0 ∨ i = j) →
      Reach (step s i r) (rank s i r) ((i+1)%4) (⟨i,r,(s i).t⟩::h)

def score (f : Role) (h : List Visit) := (h.map fun x => pay f x.i x.r x.t).sum

def Near (s v : State) := ∀ j, j < 4 →
  clip (s j).t = clip (v j).t ∧ (s j).u = (v j).u ∧ (s j).d = (v j).d

theorem periodic {a b : Nat} (e : clip a = clip b) :
    a%5 = b%5 ∧ clip (a+1) = clip (b+1) := by
  unfold clip at *
  split at e <;> split at e <;> split <;> split <;> omega

theorem turnEq {a b : Nat} (e : clip a = clip b) : left a = left b := by
  simp only [left,(periodic e).1]

theorem payEq (f i r) {a b : Nat} (e : clip a = clip b) : pay f i r a = pay f i r b := by
  have g : ∀ n, n < 11 → (a == n) = (b == n) := by
    intro n hn
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    unfold clip at e
    split at e <;> split at e <;> omega
  simp only [pay,g 5 (by decide),g 10 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide)]

theorem nextEq {s v : State} (h : Near s v) {i : Nat} (hi : i < 4) (r : Nat) :
    Near (step s i r) (step v i r) := by
  intro j hj
  obtain ⟨a,b,c⟩ := h j hj
  simp only [step,turnEq (h i hi).1,b,c]
  by_cases g : i == j <;> simp [g,a,(periodic a).2]

theorem back {f s i r} (h : within f (step s i r) = true) : within f s = true := by
  simp only [within,List.all_eq_true,List.mem_range,decide_eq_true_eq,step] at *
  intro j hj
  specialize h j hj
  have := of_decide_eq_true h; omega

theorem forward {s v f} (e : Near s v) (h : within f s = true) : within f v = true := by
  simp only [within,List.all_eq_true,List.mem_range,decide_eq_true_eq] at *
  intro j hj
  rw [←(e j hj).2.1,←(e j hj).2.2]
  exact h j hj

theorem decode {s v z} (h : Near s v) (g : same v z = true) : Near s (read z) := by
  intro j hj
  simp only [same,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨a,b⟩,c⟩ := g j hj
  have id (t) : clip (clip t) = clip t := by
    unfold clip
    split <;> first | rfl | split <;> omega
  rw [a,b,c,id]
  exact h j hj

def Ready (T : Nat → Nat) (n : Nat) (s : State) (q : Nat) :=
  ∃ k, k < n ∧ Near s (read (T k)) ∧ q ≤ price (T k)
def Pending (f : Role) (T : Nat → Nat) (n : Nat) (s : State) (i r q : Nat) :=
  ∃ k gas v b, Near s v ∧ q ≤ b ∧ gas+r=5 ∧ check f T n k gas v i r b = true

theorem simulation {f T n} (ok : Part f T n 0 n) (start : Ready T n zero 0)
    {s r j h} (w : Reach s r j h) (lim : within f s = true) :
    if r = 0 then Ready T n s (score f h) else Pending f T n s j r (score f h) := by
  induction w with
  | initial => exact start
  | @next s r j h i _ hi allowed ih =>
    specialize ih (back lim)
    have now : Pending f T n s i r (score f h) := by
      split at ih
      · rename_i hr
        subst r
        obtain ⟨k,hk,l,a⟩ := ih
        have g := ok k (Nat.zero_le _) hk
        simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at g
        exact ⟨_,5,_,_,l,a,rfl,g.2 i hi⟩
      · rw [allowed.resolve_left (by assumption)]
        exact ih
    obtain ⟨k,gas,v,b,e,lt,size,g⟩ := now
    cases gas with
    | zero => simp [check] at g
    | succ gas =>
      have neu := nextEq e hi r
      have a := (e i hi).1
      have l := forward neu lim
      have le : score f (⟨i,r,(s i).t⟩::h) ≤ b + pay f i r (v i).t := by
        change pay f i r (s i).t + score f h ≤ _
        rw [payEq f i r a]
        omega
      simp only [check,l,Bool.not_true,Bool.false_or] at g
      unfold rank
      have y : more (s i).t r = more (v i).t r := by simp only [more,turnEq a]
      rw [y]
      split at g
      · rename_i act
        simp only [act,ite_true,Nat.succ_ne_zero,ite_false]
        exact ⟨_,gas,_,_,neu,le,by omega,g⟩
      · rename_i act
        simp only [act]
        simp only [Bool.and_eq_true,decide_eq_true_eq] at g
        exact ⟨k,g.1.1,decode neu g.1.2,Nat.le_trans le g.2⟩

def Complete (f : Role) (s : State) (h : List Visit) :=
  (∃ i, Reach s 0 i h) ∧ within f s = true ∧
  ∀ j, j < 4 → 11 ≤ (s j).t ∧ (s j).t % 5 = 1

def Verdict (f : Role) (s : State) (q : Nat) : Prop := match f with
  | .F => q = 0
  | .W => q ≤ 10
  | .G => q ≤ 5 ∨ (q = 6 ∧ (s 1).u = 4 ∧ (s 3).u = 2 ∧ (s 0).d = 3 ∧
                    (s 1).d = 2 ∧ (s 2).d = 5 ∧ (s 3).d = 4)
  | .H => q ≤ 3 ∧ (q ≤ 2 ∨ (s 0).d < (s 2).d + 3)

theorem transfer {f s v q p} (e : Near s v) (le : q ≤ p)
    (h : conclusion f v p = true) : Verdict f s q := by
  have a := e 0 (by decide)
  have b := e 1 (by decide)
  have c := e 2 (by decide)
  have d := e 3 (by decide)
  cases f <;> simp only [conclusion,Verdict,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at h ⊢ <;> omega

theorem certified {f T n} (ok : Part f T n 0 n) (start : same zero (T 0) = true)
    (pos : 0 < n) {s h} (c : Complete f s h) : Verdict f s (score f h) := by
  obtain ⟨⟨i,w⟩,lim,last⟩ := c
  have root : Ready T n zero 0 :=
    ⟨0,pos,decode (s:=zero) (fun _ _ => ⟨rfl,rfl,rfl⟩) start,Nat.zero_le _⟩
  have sol := simulation ok root w lim
  simp only [ite_true] at sol
  obtain ⟨j,jl,e,le⟩ := sol
  have g := ok j (Nat.zero_le _) jl
  have d : done (read (T j)) = true := by
    simp only [done,List.all_eq_true,List.mem_range,beq_iff_eq]
    intro k hk
    rw [←(e k hk).1]
    specialize last k hk
    unfold clip
    split <;> omega
  simp only [test,d,Bool.not_true,Bool.false_or,Bool.and_eq_true] at g
  exact transfer e le g.1
end Nine

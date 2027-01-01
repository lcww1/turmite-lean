import Extra
namespace Nine.Extra

def extra (h : List Visit) := (h.map fun x => bonus x.i x.r x.t).sum

def earned (f : Role) (h : List Visit) := Nine.score f h + extra h

theorem bonusEq (i r) {a b : Nat} (e : clip a = clip b) :
    bonus i r a = bonus i r b := by
  have x : (a == 5) = (b == 5) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    unfold clip at e
    split at e <;> split at e <;> omega
  simp only [bonus,x]

def Pending (f : Role) (T : Nat → Nat) (n : Nat) (s : State) (i r q : Nat) :=
  ∃ k gas v b, Near s v ∧ q ≤ b ∧ gas+r=5 ∧ check f T n k gas v i r b = true

theorem simulation {f T n} (ok : Part f T n 0 n) (start : Ready T n zero 0)
    {s r j h} (w : Reach s r j h) (lim : within f s = true) :
    if r = 0 then Ready T n s (earned f h) else Pending f T n s j r (earned f h) := by
  induction w with
  | initial => exact start
  | @next s r j h i _ hi allowed ih =>
    specialize ih (back lim)
    have now : Pending f T n s i r (earned f h) := by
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
      have le : earned f (⟨i,r,(s i).t⟩::h) ≤ b + (pay f i r (v i).t + bonus i r (v i).t) := by
        simp only [earned,Nine.score,extra,List.map_cons,List.sum_cons] at lt ⊢
        rw [payEq f i r a,bonusEq i r a]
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

theorem certified {f T n} (ok : Part f T n 0 n) (start : same zero (T 0) = true)
    (pos : 0 < n) {s h} (c : Complete f s h) : earned f h ≤ 6 := by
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
  exact Nat.le_trans le (of_decide_eq_true g.1)
end Nine.Extra

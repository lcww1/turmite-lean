import Fork

namespace TurmiteLean.Highways.Excursions
open Memory Short
variable {w : Word} {s : State} {a b n D k : Nat}

def displacement (w : Word) (s : State) (a b : Nat) : Cell :=
  ((pos w s b).1-(pos w s a).1,(pos w s b).2-(pos w s a).2)

theorem same_forever (hab : a<b) (hd : dir w s b=dir w s a)
    (eq : ∀ i, turnAt w s (b+i)=turnAt w s (a+i)) :
    Translates w s a (b-a) (displacement w s a b) := by
  have hp : pos w s b=shift (displacement w s a b) (pos w s a) := by
    apply Prod.ext <;> simp [shift,displacement] <;> omega
  intro t ht
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show a+i+(b-a)=b+i by omega]
  exact (shifted hd hp (n:=i) (fun j _ => eq j)).1

theorem first_difference (hd : dir w s b=dir w s a)
    (common : ∀ i, i<n → turnAt w s (b+i)=turnAt w s (a+i))
    (diff : ¬∀ i, turnAt w s (b+i)=turnAt w s (a+i)) :
    ∃ j, n≤j ∧ Fork w s a b j := by
  obtain ⟨j,u,h⟩ := exists_least_nat _ (Classical.not_forall.mp diff)
  exact ⟨j,Nat.le_of_not_lt (fun lt => u (common j lt)),hd,
    fun i hi => Classical.byContradiction (h i hi),u⟩

/-- Even if the next turns have not yet been seen, matching histories ending
in a return to the same pose already force an old read, possibly in the future. -/
theorem forced_by_return (mix : Mixed w) (valid : Valid w s) (pred : Predicts w k)
    (hab : a<b) (hp : pos w s b=pos w s a) (hd : dir w s b=dir w s a)
    (common : ∀ i, i<k*D → turnAt w s (b+i)=turnAt w s (a+i)) :
    ∃ j, k*D≤j ∧ Fork w s a b j ∧ pos w s (b+j)=pos w s (a+j) ∧
      (AtSite w s a j D ∨ AtSite w s b j D) := by
  have diff : ¬∀ i, turnAt w s (b+i)=turnAt w s (a+i) := by
    intro h
    have ne := nonzero_shift mix valid (Nat.sub_pos_of_lt hab) (same_forever hab hd h)
    exact ne (by simp [displacement,hp])
  obtain ⟨j,lo,e⟩ := first_difference hd common diff
  have align : pos w s b=shift (0,0) (pos w s a) := by simp [shift,hp]
  have p := (shifted hd align e.2.1).1
  exact ⟨j,lo,e,by simpa [shift] using p,locate valid pred e lo⟩

def Branches (w : Word) (s : State) :=
  ∀ N n, ∃ a b j, N≤a ∧ a<b ∧ n≤j ∧ Fork w s a b j

theorem branches (mix : Mixed w) (valid : Valid w s) (nh : ¬Highway w s) : Branches w s := by
  intro N m
  obtain ⟨f,tag⟩ := window_codes valid m
  obtain ⟨i,j,hij,same⟩ := finite_sequence_repeats ⟨List.finRange _,List.mem_finRange⟩
    (fun i => f (N+i))
  obtain ⟨hd,history⟩ := tag _ _ same.symm
  have h : N+i<N+j := by omega
  have diff : ¬∀ t, turnAt w s (N+j+t)=turnAt w s (N+i+t) := by
    intro eq
    have tr := same_forever h hd eq
    have hp := Nat.sub_pos_of_lt h
    exact nh ⟨_,_,_,hp,nonzero_shift mix valid hp tr,tr⟩
  obtain ⟨l,r,e⟩ := first_difference (n:=m) hd
    (fun t ht => congrArg (letter w) (history t ht)) diff
  exact ⟨_,_,_,by omega,h,r,e⟩

theorem unbounded_of_branches (valid : Valid w s) (pred : Predicts w k) (h : Branches w s) :
    ¬BoundedMemory w s := by
  rintro ⟨d,m,short⟩
  obtain ⟨a,b,r,lo,lt,ge,e⟩ := h m (k*d)
  rcases locate valid pred e ge with ⟨i,_,_,u⟩|⟨i,_,_,u⟩
  · exact short (a+i) (by omega) u
  · exact short (b+i) (by omega) u

theorem branches_iff (mix : Mixed w) (valid : Valid w s) (pred : Predicts w k) (paint : Painted s) :
    Branches w s ↔ ¬Highway w s :=
  ⟨fun h hh => unbounded_of_branches valid pred h (hh.memory paint),branches mix valid⟩

/-- Repeated occurrences at the same pose with a common future turn block,
at arbitrarily late starting times, force arbitrarily long read ages.
No comparison between the actual colours on the two blocks is required. -/
def ClosedBlocks (w : Word) (s : State) :=
  ∀ N n, ∃ a b, N≤a ∧ a<b ∧ pos w s b=pos w s a ∧ dir w s b=dir w s a ∧
    ∀ i, i<n → turnAt w s (b+i)=turnAt w s (a+i)

theorem closed_of_recurrent {z : Cell} (valid : Valid w s) (recurs : Recurrent w s z) :
    ClosedBlocks w s := by
  intro N n
  obtain ⟨f,tag⟩ := window_codes valid n
  let visit (t) := Classical.choose (recurs t)
  have spec (t) : t≤visit t ∧ pos w s (visit t)=z := Classical.choose_spec (recurs t)
  let times (i : Nat) := Nat.rec (motive:=fun _ => Nat) (visit N) (fun _ y => visit (y+1)) i
  have info (i) : N≤times i ∧ pos w s (times i)=z := by
    induction i with
    | zero => exact spec N
    | succ i ih =>
      have p : times i+1≤times (i+1) := (spec (times i+1)).1
      exact ⟨by omega,(spec (times i+1)).2⟩
  have rising {i j} (lt : i<j) : times i<times j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have p : times j+1≤times (j+1) := (spec (times j+1)).1
      by_cases e : i=j
      · subst i;omega
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (ih (by omega))) p
  obtain ⟨i,j,hij,same⟩ := finite_sequence_repeats ⟨List.finRange _,List.mem_finRange⟩ (fun i => f (times i))
  obtain ⟨hd,h⟩ := tag _ _ same.symm
  exact ⟨_,_,(info i).1,rising hij,(info j).2.trans (info i).2.symm,hd,
    fun t ht => congrArg (letter w) (h t ht)⟩

theorem unbounded_of_closed (mix : Mixed w) (valid : Valid w s) (pred : Predicts w k)
    (ret : ClosedBlocks w s) : ¬BoundedMemory w s := by
  apply unbounded_of_branches valid pred
  intro N n
  obtain ⟨a,b,lo,h,p,d,c⟩ := ret N (k*n+n)
  have diff : ¬∀ i, turnAt w s (b+i)=turnAt w s (a+i) := by
    intro e
    exact nonzero_shift mix valid (Nat.sub_pos_of_lt h) (same_forever h d e) (by simp [displacement,p])
  obtain ⟨j,hj,g⟩ := first_difference d c diff
  exact ⟨a,b,j,lo,h,by omega,g⟩
end TurmiteLean.Highways.Excursions

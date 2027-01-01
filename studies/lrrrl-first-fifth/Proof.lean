import Core
namespace FirstFifth

theorem clip_left (x : Nat) : left (clip x) = left x := by
  have h : clip x % 5 = x % 5 := by unfold clip; split <;> omega
  simp only [left,h]
theorem clip_next (x : Nat) : advance (clip x) = clip (x+1) := by
  simp only [advance,clip,beq_iff_eq]
  repeat
    first | omega | split
theorem clip_pay (f m i x) : pay f m i (clip x) = pay f m i x := by
  have a : (clip x == 4) = (x == 4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,clip]
    split <;> omega
  have b : (clip x == 0) = (x == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,clip]
    split <;> omega
  simp only [pay,a,b]

def Represents (z m : Nat) (t u : Nat → Nat) (d s : Nat) :=
  mode z = m ∧ delta z = d ∧ points z = s ∧
  ∀ j, j < 4 → clock z j = clip (t j) ∧ used z j = u j

theorem simulation {f T n} (ok : Part f T n 0 n) (start : initial T n = true)
    {m t u d s} (w : Reach f m t u d s) (bound : ∀ j, j < 4 → u j ≤ cap f j) :
    ∃ k, k < n ∧ Represents (T k) m t u d s := by
  induction w with
  | start =>
    simp only [initial,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
      List.mem_range] at start
    exact ⟨0,start.1.1.1.1,start.1.1.1.2,start.1.1.2,start.1.2,start.2⟩
  | @step m t u d s i _ hi hm ih =>
    obtain ⟨k,hk,r,v,b,p⟩ := ih (by
      intro j hj
      specialize bound j hj
      unfold addAt at bound
      omega)
    have e := ok k (Nat.zero_le _) hk
    simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at e
    have g := e.2 i hi
    have c := (p i hi).1
    have ri : reg f i < 4 := by unfold reg; split <;> omega
    have l := (p _ ri).2
    have hc := bound _ ri
    simp only [addAt,ite_true] at hc
    simp only [edge,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,List.all_eq_true,List.mem_range,r,v,b,c,l,turn,cost,diff,
      clip_left,clip_pay] at g
    have yes : (m == 4 || m == i) = true := by simpa using hm
    simp only [cost,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hc
    simp only [yes,decide_eq_true hc,Bool.true_and,Bool.true_eq_false,false_or] at g
    obtain ⟨⟨⟨⟨a,h⟩,h'⟩,h''⟩,rest⟩ := g
    refine ⟨_,a,?_,?_,h'',?_⟩
    · simpa only [turn,beq_iff_eq] using h
    · simpa only [diff,beq_iff_eq,Bool.and_eq_true] using h'
    intro j hj
    obtain ⟨ct,cu⟩ := rest j hj
    obtain ⟨pt,pu⟩ := p j hj
    simp only [pt,pu,addAt,clip_next] at ct cu
    simp only [ct,cu,addAt,cost]
    by_cases hq : i = j <;> simp [hq]

theorem certified {f T n} (ok : Part f T n 0 n) (start : initial T n = true) :
    Valid f := by
  intro t u d s w bound last
  obtain ⟨k,hk,r,v,b,p⟩ := simulation ok start w bound
  have e := ok k (Nat.zero_le _) hk
  have last1 : ∀ j, j < 4 → clock (T k) j = 6 ∨ clock (T k) j = 11 := by
    intro j hj
    rw [(p j hj).1]
    obtain ⟨a,c⟩ := last.1 j hj
    unfold clip
    split <;> omega
  have last2 : terminal f (T k) = true := by
    simp only [terminal,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
      List.mem_range,r,v]
    refine ⟨⟨True.intro,last1⟩,?_⟩
    rcases last.2 with ⟨hf,h,d'⟩|⟨hf,d'⟩|hf
    · have g := (last.1 2 (by decide)).2
      left
      left
      refine ⟨⟨hf,?_⟩,d'⟩
      rw [(p 2 (by decide)).1]
      unfold clip
      split <;> omega
    · exact Or.inl (Or.inr ⟨hf,d'⟩)
    · exact Or.inr hf
  simp only [test,last2,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,b] at e
  simpa only [beq_iff_eq] using e.1
end FirstFifth

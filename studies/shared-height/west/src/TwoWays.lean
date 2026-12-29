import SecondPass
/-! The column after its second ascending pass. A conditional two-step
classification. No assertion that the next approach will take either exit. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace TurmiteLean.Highways.West
open Memory Short

def alignedHead (s : State) :=
  (s.cell.1 + s.cell.2)%2 =
    match s.heading with
    | .west | .east => 1
    | .north | .south => 0

theorem aligned_from_blank (w : Word) (t : Nat) :
    alignedHead (walk w blank t) := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [walk]
    generalize walk w blank j = u at ih ⊢
    rcases u with ⟨⟨a,b⟩,d,f⟩
    simp only [alignedHead,step,State.read] at *
    cases d <;> cases ((w.turns[f (a,b)]?).getD .left) <;>
      simp [Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour] at * <;> omega

def profile (y : Int) : Nat :=
  if -22 ≤ y ∧ y ≤ 27 then 3 else if y = -23 ∨ 28 ≤ y ∧ y ≤ 32 then 1 else 0

def Column (s : State) (t : Nat) := ∀ y, ink LRRLL s t (-53,y) = profile y

theorem right_zone {s : State} {t : Nat} (h : Column s t) (y : Int) :
    letter LRRLL (ink LRRLL s t (-53,y)) = .right ↔ y = -23 ∨ 28 ≤ y ∧ y ≤ 32 := by
  rw [h,profile]
  split_ifs with m n
  · have e : letter LRRLL 3 = .left := rfl
    rw [e]
    simp
    omega
  · exact iff_of_true rfl n
  · have e : letter LRRLL 0 = .left := rfl
    rw [e]
    simp
    omega

theorem exits {s : State} {t : Nat} {y : Int}
    (p : AtPose s t (-53) y .west) (h : Column s t) (even : y%2 = 0) :
    (y = 32 ∧ AtPose s (t+2) (-54) 33 .west) ∨
    (y = -22 ∧ AtPose s (t+2) (-54) (-23) .west) ∨
    (y ≠ 32 ∧ y ≠ -22 ∧ ∃ v, AtPose s (t+2) (-52) v .east) := by
  have start : turnAt s t = .right ↔ y = -23 ∨ 28 ≤ y ∧ y ≤ 32 := by
    rw [turnAt,read_here p]
    exact right_zone h y
  by_cases hi : y = 32
  · subst y
    exact Or.inl ⟨rfl,(corner p ((h 32).trans rfl) ((h 33).trans rfl)).2.1⟩
  by_cases top : 28 ≤ y ∧ y ≤ 32
  · have q : AtPose s (t+1) (-53) (y+1) .north := move p (start.mpr (Or.inr top))
    have b : turnAt s (t+1) = .right := by
      rw [turnAt,read_here q,preserve p _ _ (by simp)]
      exact (right_zone h _).mpr (by omega)
    exact Or.inr (Or.inr ⟨hi,by omega,y+1,move q b⟩)
  have a : turnAt s t = .left := by
    have z : turnAt s t ≠ .right := mt start.mp (by omega)
    cases k : turnAt s t <;> simp_all only [ne_eq]
  have q : AtPose s (t+1) (-53) (y-1) .south := move p a
  have b : turnAt s (t+1) = .right ↔ y-1 = -23 ∨ 28 ≤ y-1 ∧ y-1 ≤ 32 := by
    rw [turnAt,read_here q,preserve p _ _ (by simp)]
    exact right_zone h _
  by_cases lo : y = -22
  · subst y
    exact Or.inr (Or.inl ⟨rfl,move q (b.mpr (by omega))⟩)
  have k : turnAt s (t+1) = .left := by
    have z : turnAt s (t+1) ≠ .right := mt b.mp (by omega)
    cases j : turnAt s (t+1) <;> simp_all only [ne_eq]
  exact Or.inr (Or.inr ⟨hi,lo,y-1,move q k⟩)

theorem blank_exits {t : Nat} {y : Int}
    (p : AtPose blank t (-53) y .west) (h : Column blank t) :
    (y = 32 ∧ AtPose blank (t+2) (-54) 33 .west) ∨
    (y = -22 ∧ AtPose blank (t+2) (-54) (-23) .west) ∨
    (y ≠ 32 ∧ y ≠ -22 ∧ ∃ v, AtPose blank (t+2) (-52) v .east) := by
  apply exits p h
  have a := aligned_from_blank LRRLL t
  unfold alignedHead at a
  change ( (pos LRRLL blank t).1 + (pos LRRLL blank t).2 )%2 =
    (match dir LRRLL blank t with | .west | .east => 1 | .north | .south => 0) at a
  rw [p.1,p.2] at a
  norm_num at a
  omega

/-- At the upper exit, even a landing at the forecast coordinates
would have a different twelfth turn after this second pass. -/
theorem upper_exit {s : State} {t : Nat}
    (p : AtPose s t (-53) 32 .west) (h : Column s t)
    (bare : ∀ y, ink LRRLL s t (-54,y) = 0) :
    let u := walk LRRLL s (t+2)
    AtPose u 0 (-54) 33 .west ∧ Pairs u 2 ∧
    turnAt u 8 = .left ∧ turnAt u 9 = .left ∧
    turnAt u 10 = .right ∧ turnAt u 11 = .left ∧
    AtPose u 11 (-53) 27 .south ∧ AtPose u 12 (-52) 27 .east := by
  let u := walk LRRLL s (t+2)
  obtain ⟨q,w,e⟩ := corner p ((h 32).trans rfl) ((h 33).trans rfl)
  have at0 : AtPose u 0 (-54) 33 .west := w
  have out (y : Int) : Outer u (-54) y := by
    have left (b : Int) : letter LRRLL (u.symbols (-54,b)) = .left := by
      change letter LRRLL (ink LRRLL s (t+2) (-54,b)) = _
      rw [preserve q _ _ (by simp),preserve p _ _ (by simp),bare]
      rfl
    exact ⟨left _,left _⟩
  have kept (y : Int) (l : y ≤ 31) : u.symbols (-53,y) = profile y := by
    change ink LRRLL s (t+2) (-53,y) = _
    rw [preserve q _ _ (by simp;omega),preserve p _ _ (by simp;omega),h]
  have turns (y : Int) (l : 28 ≤ y) (b : y ≤ 31) :
      letter LRRLL (u.symbols (-53,y)) = .right := by
    have k : profile y = 1 := by unfold profile;split_ifs <;> omega
    rw [kept y b,k]
    rfl
  have basis : Strip u (-54) 33 2 := by
    refine ⟨at0,?_⟩
    intro j l
    refine ⟨out _,?_⟩
    interval_cases j
    · have r : letter LRRLL (u.symbols (-53,32)) = .right := by
        change letter LRRLL (ink LRRLL s (t+2) (-53,32)) = _
        rw [e];rfl
      exact ⟨r,turns 31 (by decide) (by decide)⟩
    · exact ⟨turns 30 (by decide) (by decide),turns 29 (by decide) (by decide)⟩
  exact ⟨at0,turn_eleven basis (out 29) (turns 28 le_rfl (by decide))
    ((kept 27 (by decide)).trans rfl)⟩

theorem lower_exit {s : State} {t : Nat}
    (p : AtPose s t (-53) (-22) .west) (h : Column s t)
    (bare : ∀ y, ink LRRLL s t (-54,y) = 0) :
    let u := walk LRRLL s (t+2)
    AtPose u 0 (-54) (-23) .west ∧ turnAt u 0 = .left ∧
      turnAt u 1 = .left ∧ turnAt u 2 = .left ∧ AtPose u 3 (-53) (-23) .north := by
  let u := walk LRRLL s (t+2)
  have a : turnAt s t = .left := by rw [turnAt,read_here p,h];rfl
  have q : AtPose s (t+1) (-53) (-23) .south := move p a
  have b : turnAt s (t+1) = .right := by
    rw [turnAt,read_here q,preserve p _ _ (by decide),h];rfl
  have at0 : AtPose u 0 (-54) (-23) .west := move q b
  have left (y : Int) : letter LRRLL (u.symbols (-54,y)) = .left := by
    change letter LRRLL (ink LRRLL s (t+2) (-54,y)) = _
    rw [preserve q _ _ (by simp),preserve p _ _ (by simp),bare];rfl
  have last : letter LRRLL (u.symbols (-53,-24)) = .left := by
    change letter LRRLL (ink LRRLL s (t+2) (-53,-24)) = _
    rw [preserve q _ _ (by decide),preserve p _ _ (by decide),h];rfl
  have st : Strip u (-54) (-23) 0 := ⟨at0,fun i l => by omega⟩
  obtain ⟨i,j,_,k,v⟩ := strip_stop st ⟨left _,left _⟩ last
  exact ⟨at0,i,j,k,v⟩

end TurmiteLean.Highways.West

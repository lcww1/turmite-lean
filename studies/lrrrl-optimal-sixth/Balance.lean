import Proof
namespace Nine

def incoming (h : List Visit) (k : Nat) :=
  (h.map fun v => if v.i == k && v.r != 0 then 1 else 0).sum
def runs (h : List Visit) :=
  (h.map fun v => if v.r != 0 && left v.t then 1 else 0).sum

def tally (t : Nat) := 8*(t/5)+(2*(t%5)-1)
theorem tallyNext (t : Nat) :
    tally (t+1) = tally t + (if left t then 1 else 2) := by
  simp only [tally,left,Bool.or_eq_true,beq_iff_eq]
  split <;> omega

def passed (i r k : Nat) := if (k+4-i)%4 ≥ 4-r then 1 else 0
def predEdge (k : Nat) := (k+3)%4
def due (i r k : Nat) := if i == k && r != 0 then 1 else 0
def omitted (i r k : Nat) (l : Bool) :=
  if r != 0 && l && decide ((k+4-i)%4 < 4-r) then 1 else 0

-- Accounting for the edges already traversed in an unfinished excursion.
def localRule (i r k : Nat) (l : Bool) : Prop :=
  let a := predEdge k
  let c := if r != 0 && l then 1 else 0
  let q := if i == k && r == 0 && !l then 1 else 0
  let b := if i == k then (if l then 1 else 2) else 0
  let v := if l == (r == 0) then r+1 else 0
  let j := (i+1)%4
  passed i r a + omitted i r a l + due j v k = c + passed j v a ∧
  passed i r a + passed i r k + b + omitted i r a l + omitted i r k l + due j v k =
    due i r k + 2*c + passed j v a + passed j v k + 2*q

set_option maxHeartbeats 2000000 in
theorem localOk (i r k : Nat) (l : Bool) (hi : i<4) (hr : r<5) (hk : k<4)
    (hl : r=4 → l=true) : localRule i r k l := by
  have g : ∀ a : Fin 4, ∀ b : Fin 5, ∀ c : Fin 4, ∀ z : Bool,
      b.val = 4 → z = true → localRule a.val b.val c.val z := by
    unfold localRule
    decide +kernel
  have p : ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 4, ∀ z : Bool,
      localRule a.val b.val c.val z := by
    unfold localRule
    decide +kernel
  by_cases m : r=4
  · exact g ⟨i,hi⟩ ⟨r,hr⟩ ⟨k,hk⟩ l m (hl m)
  · exact p ⟨i,hi⟩ ⟨r,by omega⟩ ⟨k,hk⟩ l

def Book (s : State) (i r : Nat) (h : List Visit) (k : Nat) :=
  let a := predEdge k
  incoming h k + (s a).d + due i r k = runs h + passed i r a ∧
  tally (s k).t + (s a).d + (s k).d + due i r k =
    2*runs h + passed i r a + passed i r k + 2*(s k).u

theorem short {f T n} (ok : Part f T n 0 n) (root : Ready T n zero 0)
    {s r i h} (w : Reach s r i h) (c : within f s = true) : r < 5 := by
  have v := simulation ok root w c
  split at v
  · omega
  · obtain ⟨_,g,_,_,_,_,a,b⟩ := v
    cases g with
    | zero => simp [check] at b
    | succ => omega

theorem account {f T n} (ok : Part f T n 0 n) (root : Ready T n zero 0)
    {s r j h} (w : Reach s r j h) (c : within f s = true) (k : Nat) (hk : k<4) :
    Book s j r h k := by
  induction w with
  | initial =>
    have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases e with a|a|a|a <;> subst k <;> unfold Book <;> decide
  | @next s r j h i prev hi allow ih =>
    have a := back c
    specialize ih a
    have g := short ok root prev a
    have g' := short ok root (Reach.next prev hi allow) c
    have z := localOk i r k (left (s i).t) hi g hk (by
      intro h4
      by_cases l : left (s i).t = true
      · exact l
      · simp [rank,more,h4,l] at g')
    have nz : Book s i r h k := by
      rcases allow with e|e
      · subst r
        have p (x t : Nat) : passed x 0 t = 0 := by unfold passed; split <;> omega
        simpa [Book,p,due] using ih
      · rw [e]; exact ih
    have tt : tally ((step s i r k).t) =
        tally (s k).t + if i == k then (if left (s i).t then 1 else 2) else 0 := by
      by_cases h : i=k
      · subst i
        simp [step,tallyNext]
      · simp [step,h]
    unfold Book at nz ⊢
    dsimp only at nz ⊢
    rw [tt]
    simp only [step,rank,more,incoming,runs,List.map_cons,List.sum_cons] at nz ⊢
    simp only [localRule,omitted,due] at z
    simp only [due] at nz ⊢
    clear tt g g' ih c a
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,Nat.mul_add] at z nz ⊢
    omega

theorem atEnd {f T n} (ok : Part f T n 0 n) (root : Ready T n zero 0)
    {s h} (fin : Complete f s h) (k : Nat) (hk : k<4) :
    incoming h k + (s (predEdge k)).d = runs h ∧
    8*((s k).t/5)+1 + (s (predEdge k)).d + (s k).d = 2*runs h + 2*(s k).u := by
  obtain ⟨⟨i,w⟩,c,last⟩ := fin
  have eq := account ok root w c k hk
  have p (x t : Nat) : passed x 0 t = 0 := by unfold passed; split <;> omega
  specialize last k hk
  simp only [Book,p,due,tally,Nat.add_zero] at eq
  simp at eq
  omega
end Nine

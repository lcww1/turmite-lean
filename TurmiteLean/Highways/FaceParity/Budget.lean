import TurmiteLean.Highways.FaceParity.Faces
namespace TurmiteLean.Highways.FaceParity
open TurmiteLean TurmiteLean.Highways
namespace Credit
variable {w : Word} (p : Plan w)

def total (f : Cell → Nat) (qs : List Cell) := (qs.map f).sum

theorem replace (f g : Cell → Nat) (x : Cell) (same : ∀ y, y ≠ x → f y = g y)
    (qs : List Cell) (nd : qs.Nodup) :
    total g qs + (if x ∈ qs then f x else 0) =
    total f qs + (if x ∈ qs then g x else 0) := by
  induction qs with
  | nil => simp [total]
  | cons y l ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp nd
    have q := ih h
    by_cases e : x=y
    · subst y
      simp [n] at q
      simp only [total] at *
      simp; omega
    · have t := same y (Ne.symm e)
      simp only [total] at *
      simp [e,t]; omega

def funds (p : Plan w) (s : State) (z : Cell) := p.bank (s.symbols z)

theorem debit (s : State) (v : s.read < w.turns.length) (qs : List Cell) (nd : qs.Nodup)
    (hx : s.cell ∈ qs) :
    p.rate * cost (act w s.read) (p.mark s.read) + total (funds p (step w s)) qs
      + 1 ≤ p.rate + total (funds p s) qs := by
  have h := replace (funds p s) (funds p (step w s)) s.cell
    (by intro y hy; simp [funds,step,hy]) qs nd
  have f : funds p (step w s) s.cell = p.bank ((s.read+1)%w.turns.length) := by
    simp [funds,step]
  have b : funds p s s.cell = p.bank s.read := rfl
  simp only [hx,ite_true,f,b] at h
  have hp := p.price ⟨s.read,v⟩
  dsimp only at hp
  omega

def visits (w : Word) : Nat → Nat
  | 0 => 0
  | t+1 => visits w t + home (orbit w t)

theorem account (t : Nat) (qs : List Cell) (nd : qs.Nodup) :
    t + p.rate * reserve p.mark (orbit w t) + total (funds p (orbit w t)) qs
      ≤ p.rate * visits w t := by
  induction t generalizing qs with
  | zero =>
    have h : total (funds p blank) qs = 0 := by
      clear nd
      induction qs <;> simp_all [total,funds,blank,p.zero]
    change 0 + p.rate * reserve p.mark blank + total (funds p blank) qs ≤ 0
    rw [h]; simp [reserve,room,blank,face]
  | succ t ih =>
    let s := orbit w t
    have v : s.read < w.turns.length := orbit_symbol_lt w t _
    have l := Nat.mul_le_mul_left p.rate (localTime p s v (invariant p t))
    simp only [Nat.mul_add,Nat.mul_one] at l
    rw [orbit,visits]
    change t+1 + p.rate * reserve p.mark (step w s) + total (funds p (step w s)) qs
      ≤ p.rate * (visits w t + home s)
    have go (xs : List Cell) (n : xs.Nodup) (mem : s.cell ∈ xs) :
        t+1 + p.rate * reserve p.mark (step w s) + total (funds p (step w s)) xs
        ≤ p.rate * (visits w t + home s) := by
      have prior : t + p.rate * reserve p.mark s + total (funds p s) xs ≤ p.rate * visits w t := ih xs n
      have h := debit p s v xs n mem
      rw [Nat.mul_add]
      omega
    by_cases m : s.cell ∈ qs
    · exact go qs nd m
    · have h := go (s.cell::qs) (List.nodup_cons.mpr ⟨m,nd⟩) (by simp)
      simp only [total,List.map_cons,List.sum_cons] at h ⊢
      omega

include p in
theorem frequency (t : Nat) : t ≤ p.rate * visits w t := by
  have h := account p t [] (by simp)
  omega

def recurrent (w : Word) : Prop := ∀ b : Nat, ∃ t, b ≤ t ∧ room (orbit w t) = (0,0)
include p in
theorem returns : recurrent w := by
  intro b
  apply Classical.byContradiction
  intro hn
  have eq (n : Nat) : visits w (b+n) = visits w b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ne : room (orbit w (b+n)) ≠ (0,0) := fun e => hn ⟨b+n,by omega,e⟩
      rw [Nat.add_succ,visits,ih]
      simp [home,flag,ne]
  have contra := frequency p (b+(p.rate*visits w b+1))
  rw [eq] at contra
  omega

def excluded (w : Word) := ¬ TranslatedTail (fun t => (orbit w t).cell)
include p in
theorem noHighway : excluded w := by
  intro h
  obtain ⟨n₀,h₀⟩ := eventually_avoids _ h (0,0)
  obtain ⟨n₁,h₁⟩ := eventually_avoids _ h (-1,0)
  obtain ⟨n₂,h₂⟩ := eventually_avoids _ h (-1,-1)
  obtain ⟨n₃,h₃⟩ := eventually_avoids _ h (0,-1)
  obtain ⟨t,ht,e⟩ := returns p (n₀+n₁+n₂+n₃)
  have y := old (orbit w t)
  rw [e] at y
  generalize he : (orbit w t).heading = k at y
  cases k
  · exact h₀ t (by omega) y.symm
  · exact h₃ t (by omega) y.symm
  · exact h₂ t (by omega) y.symm
  · exact h₁ t (by omega) y.symm
end Credit
end TurmiteLean.Highways.FaceParity

module
public import Upper
public import Debit
@[expose] public section


/- Map physical time to immutable tick IDs. Count the crossings at selected sites by removing one site at a time and applying the single-site phase potential. -/

namespace Ant
variable [c : Clock]
open Dir Debit
def ends (p : P) : P × P :=
 if diag p % 2 = 0 then (nw p N,nw p S) else (nw p E,nw p W)
def tick (t : Nat) : Tick := ⟨t,(run t).p,face t,phase (run t)⟩
def raw (t : Nat) := (List.range t).map tick
theorem snoc (t : Nat) : raw (t+1) = raw t ++ [tick t] := by simp [raw,List.range_succ]
theorem chronological (t : Nat) : Chron (raw t) :=
 List.pairwise_map.mpr List.pairwise_lt_range

theorem incident (t : Nat) (x : Tick) (h : x ∈ raw t) :
 x.face = (ends x.site).1 ∨ x.face = (ends x.site).2 := by
 obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
 simp only [tick,face,ends,color]
 cases (run i).d <;> simp [axis]

-- Keep the actual local departure number separate from its label.
theorem extend (p : P) (l : List Tick) (k n : Nat)
 (hk : c.label n ≤ k)
 (h : ∀ i y, l[i]? = some y → y.site = p →
    y.phase = c.label (n+((l.take i).filter (fun z => decide (z.site=p))).length)) :
 Reads p k l := by
 induction l generalizing k n with
 | nil => trivial
 | cons y ys ih =>
   by_cases a : y.site = p
   · rw [Reads, ite_eq_left a]
     have eq : y.phase = c.label n := by simpa using h 0 y rfl a
     refine ⟨by omega,ih _ (n+1) ?_ ?_⟩
     · have := c.next n; omega
     · intro i z e b
       have w := h (i+1) z (by simpa using e) b
       simp [a] at w
       rw [w]; congr 1; omega
   · rw [Reads, ite_eq_right a]
     exact ih k n hk (fun i z e b => by simpa [a] using h (i+1) z (by simpa using e) b)

theorem siteCount (p : P) (t : Nat) :
 ((raw t).filter (fun x => decide (x.site=p))).length = (run t).v p := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [snoc,List.filter_append,List.length_append,ih]
   change _ = (run t).v p + if p = (run t).p then 1 else 0
   by_cases e : p = (run t).p <;> simp [tick,e,Ne.symm]

theorem clocks (p : P) (t : Nat) : Reads p (c.label 0) (raw t) := by
 apply extend p (raw t) (c.label 0) 0 (Nat.le_refl _)
 intro i y e b
 have hi : i < t := by have := (List.getElem?_eq_some_iff.mp e).choose; simpa [raw] using this
 have eq : tick i = y := by simpa [raw,hi] using e
 subst y
 have sub : (raw t).take i = raw i := by simp [raw,← List.map_take,List.take_range, Nat.min_eq_left (Nat.le_of_lt hi)]
 rw [sub,siteCount]
 change (run i).p = p at b
 simp [tick,phase,b]

def near (d : Nat) (p : P) :=
 decide (d ≤ norm (ends p).1 ∨ d ≤ norm (ends p).2)
def total (f : Tick → Bool) (t : Nat) := ((raw t).filter f).length
theorem add (f : Tick → Bool) (t : Nat) :
 total f (t+1) = total f t + if f (tick t) then 1 else 0 := by
 unfold total
 rw [snoc,List.filter_append,List.length_append]
 cases h : f (tick t) <;> simp [h]

def readsAt (s : P → Bool) (x : Tick) := s x.site
def turns (s : P → Bool) (x : Tick) := s x.site && decide (3 ≤ x.phase)
def pot (n : Nat) := 2*c.label n - if c.label n=4 then 5 else 0
def single (p : P) (q : P) := decide (q=p)
theorem localClock (p : P) (t : Nat) :
 5*total (turns (single p)) t + pot ((run t).v p) = 2*total (readsAt (single p)) t + pot 0 := by
 induction t with
 | zero => simp [total,raw,run] <;> rfl
 | succ t ih =>
   rw [add,add]
   change _ + pot ((run t).v p + if p = (run t).p then 1 else 0) = _
   by_cases e : p = (run t).p
   · subst p
     have bd := c.bound ((run t).v (run t).p)
     have nx := c.next ((run t).v (run t).p)
     simp [pot,readsAt,single,tick,turns,phase] at ih ⊢
     grind
   simp [e,Ne.symm e,turns,readsAt,single,tick,ih]

def withoutSite (s : P → Bool) (p q : P) := s q && decide (q ≠ p)
theorem partitionSite (s : P → Bool) (p : P) (h : s p = true) (t : Nat)
 (f : (P → Bool) → Tick → Bool) (a : f = turns ∨ f = readsAt) :
 total (f s) t = total (f (withoutSite s p)) t + total (f (single p)) t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [add,add,add,ih]
   by_cases e : (tick t).site = p <;> rcases a with rfl|rfl <;>
     simp [turns,readsAt,withoutSite,single,e,h] <;> grind

theorem nearSource (t d : Nat) (h : near (d+1) (run t).p = true) : d ≤ dist t := by
 unfold near ends at h
 rw [color] at h
 unfold dist face norm
 cases e : (run t).d <;> simp [e,axis,nw,norm] at h ⊢ <;> omega

theorem nearBound (t d : Nat) : total (readsAt (near (d+1))) t ≤ tail d t := by
 induction t with
 | zero => exact Nat.zero_le _
 | succ t ih =>
   rw [add,tail]
   simp only [readsAt,tick]
   have := nearSource t d
   grind

#print axioms localClock
end Ant

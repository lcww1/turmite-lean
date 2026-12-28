module
public import Layer
@[expose] public section
namespace Layer
open Ant Local
local instance : Clock := clock 1
set_option maxHeartbeats 4000000

-- Latest time strictly before t when the active face is outside s.
def latest (s : P → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if s (face i) then latest s i else i

theorem outside (s : P → Bool) (z : s (0,0)=false) (t : Nat) :
    s (face (latest s t))=false ∧
    (0<t → latest s t<t) ∧
    (∀ i, latest s t<i → i<t → s (face i)=true) := by
  induction t with
  | zero => exact ⟨z,by omega,by intro i;omega⟩
  | succ t ih =>
    rw [latest]
    split
    · rename_i e
      have h : t≠0 := by intro a;subst t;change s (0,0)=true at e;grind
      refine ⟨ih.1,by have := ih.2.1 (by omega);omega,?_⟩
      intro i lo hi
      by_cases b : i=t
      · exact b ▸ e
      exact ih.2.2 i lo (by omega)
    · exact ⟨by simp_all,by omega,by intro i;omega⟩

def whenIn (t : Nat) (p : P) (j : Nat) := latest (square p j) t
def supplier (t : Nat) (p : P) (j : Nat) := (run (whenIn t p j)).p
def old (t : Nat) (p : P) (j : Nat) := (run (whenIn t p j)).v (supplier t p j)
def D (t : Nat) (p : P) : Nat → Nat
  | 0 => 0
  | j+1 => D t p j + (1 + 2*(old t p j / 5))

theorem entry (t j : Nat) (p : P) (finish : p=(run t).p) (far : j+1<norm p) :
    let a := whenIn t p j
    a<t ∧ square p j (face a)=false ∧ square p j (face (a+1))=true ∧
    3 ≤ phase (run a) ∧ border (square p j) (supplier t p j)=true := by
  let a := whenIn t p j
  let s := square p j
  have z : s (0,0)=false := by simp [s,square,norm] at *;omega
  have e : s (face t)=true := by
    unfold s;rw [finish]
    unfold face;rw [square,decide_eq_true_eq]
    cases (run t).d <;> simp only [nw] <;> omega
  have v := outside s z t
  have A : a<t := v.2.1 (by
    by_cases h : t=0
    · subst t;change s (0,0)=true at e;grind
    omega)
  have b : s (face a)=false := v.1
  have c : s (face (a+1))=true := by
    by_cases h : a+1=t
    · rw [h];exact e
    exact v.2.2 _ (show a<a+1 by omega) (by omega)
  have l : 3 ≤ phase (run a) := by
    apply Classical.byContradiction
    intro no
    rw [same a (by omega),b] at c
    contradiction
  refine ⟨A,b,c,l,?_⟩
  change border s (run a).p=true
  unfold border
  rcases endsNext a l with ⟨g,h⟩|⟨g,h⟩ <;> rw [g] at b <;> rw [h] at c <;> simp [b,c]

theorem order (t j : Nat) (p : P) (finish : p=(run t).p) (far : j+2<norm p) :
    whenIn t p (j+1) < whenIn t p j := by
  have i := entry t j p finish (by omega)
  have a := entry t (j+1) p finish far
  dsimp only at i a
  have z : square p j (0,0)=false := by simp [square,norm] at *;omega
  have h : square p (j+1) (face (whenIn t p j))=true := by
    have e := (belt p j _ i.2.2.2.2)
    simp only [edgeBand,Bool.and_eq_true] at e
    rw [←centered] at e
    have f := incident (whenIn t p j+1) (tick (whenIn t p j)) (by rw [snoc];simp)
    simp only [core,Bool.and_eq_true,supplier] at e
    simp only [tick] at f
    rcases f with f|f <;> rw [f] <;> grind
  by_cases b : whenIn t p (j+1) = whenIn t p j
  · rw [←b] at h; rw [a.2.1] at h; contradiction
  by_cases d : whenIn t p j < whenIn t p (j+1)
  · have f := (outside _ z t).2.2 _ d a.1
    have g := a.2.1
    simp [square] at f g;omega
  omega

theorem mono (s : P → Bool) (i t : Nat) (h : i ≤ t) :
    total (turns s) i ≤ total (turns s) t := by
  induction t with
  | zero => have : i=0 := by omega
            subst i; exact Nat.le_refl _
  | succ t ih =>
    by_cases b : i=t+1
    · subst i;exact Nat.le_refl _
    rw [add _ t]
    have := ih (by omega)
    omega

theorem costAt (a : Nat) (l : 3 ≤ phase (run a)) :
    1+2*((run a).v (run a).p/5) ≤ total (turns (single (run a).p)) (a+1) := by
  have h := localClock (run a).p a
  have y : total (readsAt (single (run a).p)) a = (run a).v (run a).p := siteCount _ _
  rw [y] at h
  rw [add]
  have e : turns (single (run a).p) (tick a)=true := by simp [turns,single,tick,l]
  rw [e,ite_eq_left rfl]
  generalize hx : (run a).v (run a).p = n at h ⊢
  change 3 ≤ (1+(run a).v (run a).p)%5 at l
  rw [hx] at l
  change 5*total _ a + (2*((1+n)%5)-if (1+n)%5=4 then 5 else 0) = 2*n+2 at h
  split at h <;> omega

theorem gate (t j : Nat) (p : P) (finish : p=(run t).p) (far : j+1<norm p) :
    1+2*(old t p j/5) ≤ B t p j := by
  have a := entry t j p finish far
  dsimp only at a
  have m := mono (single (supplier t p j)) (whenIn t p j+1) t a.1
  have w : 1+2*(old t p j/5) ≤ total (turns (single (supplier t p j))) (whenIn t p j+1) :=
    costAt _ a.2.2.2.1
  unfold B
  rw [partitionSite _ _ a.2.2.2.2 t turns (.inl rfl)]
  omega

theorem retained (t i : Nat) (p : P) (finish : p=(run t).p) (far : i<norm p) :
    i ≤ D t p i ∧ D t p i ≤ C t p i := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    have := ih (by omega)
    have g := gate t i p finish far
    have l := (ledger p i t).2
    rw [D]
    omega
#print axioms order
#print axioms retained
end Layer

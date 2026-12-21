import Transfer
namespace Sweeper.Memory

/- Coordinates of the actual blank walk are mirrored into the model frame.
   Index a site by the offset to its next read. This counts each site once. -/
def real := mirror blankLR
def atSite (s : PSt) (t : Nat) := ((runP t s).x, (runP t s).y)
def colour (s : PSt) (t : Nat) := (runP t s).p (runP t s).x (runP t s).y
def dist (s : PSt) (t d : Nat) :=
  ((runP (t+d) s).x - (runP t s).x).natAbs + ((runP (t+d) s).y - (runP t s).y).natAbs

def Due (s : PSt) (t d : Nat) : Prop :=
  colour s (t+d) ≠ 0 ∧ ∀ j, j < d → atSite s (t+j) ≠ atSite s (t+d)

def Live (s : PSt) (t d : Nat) : Prop :=
  Due s t d ∧ ∃ a, a < t ∧ atSite s a = atSite s (t+d)

def Link (s : PSt) (t d past : Nat) : Prop :=
  Due s t d ∧ 0 < past ∧ past ≤ t ∧ atSite s (t-past) = atSite s (t+d) ∧
    ∀ j, 0 < j → j < past → atSite s (t-j) ≠ atSite s (t+d)

theorem once {s : PSt} {t a b : Nat} (ha : Live s t a) (hb : Live s t b)
    (same : atSite s (t+a) = atSite s (t+b)) : a=b := by
  by_cases h : a < b
  · exact False.elim (hb.1.2 a h same)
  by_cases k : b < a
  · exact False.elim (ha.1.2 b k same.symm)
  omega

theorem real_run (n : Nat) : runP n real = mirror (runLR n blankLR) :=
  (mirrored_run n blankLR (by decide)).symm

theorem unvisited (s : PSt) (x y : Int) (k : Nat)
    (miss : ∀ a, a < k → atSite s a ≠ (x,y)) : (runP k s).p x y = s.p x y := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have ne : ¬(x=(runP n s).x ∧ y=(runP n s).y) := by
      rintro ⟨rfl,rfl⟩
      exact miss n (by omega) rfl
    rw [runP_add]
    simp only [runP,stepP,ite_eq_right ne]
    exact ih (fun a ha => miss a (by omega))

theorem due_write (s : PSt) {t d : Nat} (due : Due s t d)
    (zero : s.p (runP (t+d) s).x (runP (t+d) s).y = 0) : Live s t d := by
  refine ⟨due,?_⟩
  apply Classical.byContradiction
  intro no
  have miss (a : Nat) (ha : a < t+d) : atSite s a ≠ atSite s (t+d) := by
    by_cases b : a<t
    · exact fun eq => no ⟨a,b,eq⟩
    · have h := due.2 (a-t) (by omega)
      rwa [Nat.add_sub_of_le (by omega : t ≤ a)] at h
  exact due.1 ((unvisited s _ _ (t+d) miss).trans zero)

theorem aligned (e : Entry) (t : Nat) :
    Match (runP (I+t) prepared) (runP (E+t) real) := by
  rw [real_run]
  exact future e t

theorem matchSite (e : Entry) (i j : Nat) :
    atSite real (E+i) = atSite real (E+j) ↔ atSite prepared (I+i) = atSite prepared (I+j) := by
  simp only [atSite, (aligned e i).x, (aligned e i).y, (aligned e j).x, (aligned e j).y,
    Prod.mk.injEq]
  omega

theorem west (t : Nat) : (runP (I+t) prepared).x ≤ -274 := by
  rw [ideal_tail]
  exact half ideal.2 t

theorem matchRead (e : Entry) (i : Nat) : colour real (E+i) = colour prepared (I+i) := by
  unfold colour
  rw [(aligned e i).x,(aligned e i).y]
  exact (aligned e i).fields _ _ (west i)

theorem matchDue (e : Entry) (t d : Nat) : Due real (E+t) d ↔ Due prepared (I+t) d := by
  simp only [Due,Nat.add_assoc,Ne,matchRead e,matchSite e]

theorem matchLive (e : Entry) (t d : Nat) : Live real (E+t) d ↔ Live prepared (I+t) d := by
  constructor
  · intro h
    apply due_write _ ((matchDue e t d).mp h.1)
    rw [Nat.add_assoc]
    apply (good_ideal (initial0 0).g 0 (-14)).2.1
    have := west (t+d)
    omega
  · intro h
    apply due_write _ ((matchDue e t d).mpr h.1)
    rfl

theorem matchDistance (e : Entry) (t d : Nat) :
    dist real (E+t) d = dist prepared (I+t) d := by
  simp only [dist,Nat.add_assoc,(aligned e t).x,(aligned e t).y,
    (aligned e (t+d)).x,(aligned e (t+d)).y]
  rw [show ∀ x y c : Int, x-c-(y-c)=x-y from fun _ _ _ => by omega]
  rw [show ∀ x y c : Int, x-c-(y-c)=x-y from fun _ _ _ => by omega]

end Sweeper.Memory
#print axioms Sweeper.Memory.matchLive
#print axioms Sweeper.Memory.matchDistance

import Measures
namespace Sweeper.Memory

structure Event where
  x : Int
  z : Int
  c : Nat
  deriving DecidableEq, Repr, Inhabited

def liftY (d : Int) (e : Event) : Event := ⟨e.x,e.z+d,e.c⟩
def rise (k : Int) (w : List Event) := w.map (liftY k)
theorem riseAdd (a b : Int) (w : List Event) : rise a (rise b w) = rise (a+b) w := by
  simp only [rise,List.map_map]
  congr 1
  funext v
  simp [liftY];omega

def logN : Nat → St → List Event
  | 0, _ => []
  | n+1, s => match step s with
    | none => []
    | some u => ⟨s.x,s.y,(cell? s.g s.x s.y).getD 0⟩ :: logN n u

theorem combine {k : Nat} {s u : St} (h : runN k s = some u) (l : Nat) :
    logN (k+l) s = logN k s ++ logN l u := by
  induction k generalizing s with
  | zero =>
    simp only [runN,Option.some.injEq] at h
    subst s
    simp [logN]
  | succ k ih =>
    rw [runN] at h
    cases f : step s with
    | none => simp [f] at h
    | some v =>
      simp only [f,Option.bind_some] at h
      simp only [Nat.succ_add,logN,f,List.cons_append,ih h]

theorem stepCell {s t : St} (h : step s = some t) :
    ∃ c, cell? s.g s.x s.y = some c := by
  cases u : cell? s.g s.x s.y
  · simp [step,u] at h
  · exact ⟨_,rfl⟩

theorem framed (pre post : List Row) {k : Nat} {s u : St} (h : runN k s = some u) :
    logN k (emb pre post s) = rise pre.length (logN k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [runN] at h
    cases f : step s with
    | none => simp [f] at h
    | some v =>
      simp only [f,Option.bind_some] at h
      obtain ⟨c,he⟩ := stepCell f
      rw [logN,step_emb pre post _ _ f,logN,f]
      simp only [ih h]
      simp only [rise,List.map_cons,liftY,emb,cell?_emb pre post _ _ _ _ he,he]

theorem eventAt {k i : Nat} {s u : St} (h : runN k s = some u) (hi : i < k) :
    ∃ v c, runN i s = some v ∧ cell? v.g v.x v.y = some c ∧
      (logN k s)[i]? = some ⟨v.x,v.y,c⟩ := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    rw [runN] at h
    cases f : step s with
    | none => simp [f] at h
    | some v =>
      simp only [f,Option.bind_some] at h
      rw [logN,f]
      cases i with
      | zero =>
        obtain ⟨c,hc⟩ := stepCell f
        exact ⟨s,c,rfl,hc,by simp [hc]⟩
      | succ i =>
        obtain ⟨w,c,r,hc,ht⟩ := ih h (i:=i) (by omega)
        exact ⟨w,c,by rw [runN,f];exact r,hc,by simpa using ht⟩

def descent (tile : List Event) (y : Int) : Nat → List Event
  | 0 => []
  | n+1 => rise y tile ++ descent tile (y+2) n

def ascent (tile : List Event) (y : Int) : Nat → List Event
  | 0 => []
  | n+1 => rise (y+2*n) tile ++ ascent tile y n

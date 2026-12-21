import Halo
namespace Sweeper.Memory.Back
open Shape Band

def undo (e : Event) (s : List Site) : List Site :=
  let v := s.filter (fun p => decide (p ≠ (e.x,e.z)))
  if e.c=0 then v else (e.x,e.z)::v

theorem memUndo {e s x z} : (x,z)∈undo e s ↔
    if x=e.x ∧ z=e.z then e.c≠0 else (x,z)∈s := by
  by_cases p : e.c=0 <;> simp [undo,p] <;> grind

theorem undoClean {c e s} (h : clean c s) (he : localOK c e.x e.z) : clean c (undo e s) := by
  constructor
  · have p := List.Pairwise.filter (fun u : Site => decide (u≠(e.x,e.z))) h.1
    by_cases x : e.c=0
    · simp only [undo,x,ite_true];exact p
    · simp only [undo,x,ite_false,List.nodup_cons]
      exact ⟨by simp,p⟩
  · intro x z m
    rw [memUndo] at m
    split at m
    next a => obtain ⟨rfl,rfl⟩:=a;exact he
    next => exact h.2 _ _ m

def fits (v : List Slot) (n k : Nat) : Profile := fun l r =>
  ∃ s ∈ v, count s n k=l ∧ radius s n k=r

def operate (c : Setup) (post : List Site) : List Event → List Slot → (List Site × Bool)
  | [], [] => (post,true)
  | e::w,s::v =>
     let a := operate c post w v
     let u := undo e a.1
     (u, a.2 && correct c e u.length s)
  | _,_ => ([],false)

def verify (c : Setup) (w : List Event) (a b : List Site) (v : List Slot) :=
  let y:=operate c b w v
  decide b.Nodup && b.all (fun p => localOK c p.1 p.2) && y.2 &&
   a.all (fun p => decide (p∈y.1)) && y.1.all (fun p => decide (p∈a))

theorem operateOK {n k c f b} (hn : 60≤n) (o : Outer n k c f) (cl : clean c b)
    (w : List Event) (v : List Slot) (h : (operate c b w v).2) :
    clean c (operate c b w v).1 ∧
    Tracks n (rise (2*k) w) (f ⊔ₛ slab (2*k) (operate c b w v).1)
      (f ⊔ₛ slab (2*k) b) (fits v n k) := by
  induction w generalizing v with
  | nil =>
    cases v
    · simp only [operate,rise,List.map_nil]
      exact ⟨cl,asProfile nilTrack (by simp [fits])⟩
    · simp [operate] at h
  | cons e w ih =>
    cases v with
    | nil => simp [operate] at h
    | cons s v =>
      simp only [operate,Bool.and_eq_true] at h
      obtain ⟨p,q⟩:=ih v h.1
      let u:=(operate c b w v).1
      have ok : localOK c e.x e.z := (Bool.and_eq_true _ _ |>.mp h.2).1
      have g:=undoClean p ok
      refine ⟨g,?_⟩
      have st : Tracks n [liftY (2*k) e] (f ⊔ₛ slab (2*k) (undo e u)) (f ⊔ₛ slab (2*k) u)
          (fun i j=>i=count s n k ∧ j=radius s n k) := by
        apply stepTrack _ (area o g h.2) (jointRadius hn o g h.2)
        intro x z
        have eq : (x=e.x ∧ z-2*k=e.z) ↔ x=e.x ∧ z=e.z+2*k := by omega
        change _ ↔ if x=e.x ∧ z=e.z+2*k then e.c≠0 else (f ⊔ₛ slab (2*k) u) x z
        simp only [together,slab,memUndo,eq]
        split
        next d =>
          have nf : ¬f x z := by
            intro i;have e0:=o.apart x z i
            simp only [localOK,decide_eq_true_eq] at ok;omega
          simp only [nf,false_or]
        next _ => rfl
      apply asProfile (concat st q)
      intro i j
      simp [union,fits,eq_comm]

theorem replay {n k c f w a b v} (hn : 60≤n) (o : Outer n k c f)
    (cert : verify c w a b v) :
    Tracks n (rise (2*k) w) (f ⊔ₛ slab (2*k) a) (f ⊔ₛ slab (2*k) b) (fits v n k) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  obtain ⟨⟨⟨⟨n0,l⟩,y⟩,p⟩,q⟩:=cert
  have e : slab (2*k) a=slab (2*k) (operate c b w v).1 := by
    funext x z;apply propext
    exact ⟨p _,q _⟩
  rw [e]
  exact (operateOK hn o ⟨n0,fun x z =>l (x,z)⟩ w v y).2
end Sweeper.Memory.Back

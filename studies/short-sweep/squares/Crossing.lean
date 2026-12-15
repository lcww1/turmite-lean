import Window

/-!
# First passage of a coordinate span

The witness must use two points no earlier than a specified cutoff.
Earlier impossibility is checked even before the cutoff.
-/
namespace StripMotion
open StripGeometry

def Apart (x : Path) (a b : Nat) (d : Int) : Prop :=
  d≤(x a).1-(x b).1 ∨ d≤(x b).1-(x a).1 ∨
  d≤(x a).2-(x b).2 ∨ d≤(x b).2-(x a).2

def FirstSpan (x : Path) (q t : Nat) (d : Int) : Prop :=
  (∃ a b,q≤a ∧ a≤t ∧ q≤b ∧ b≤t ∧ Apart x a b d) ∧
  (∀ a b,a<t → b<t → ¬Apart x a b d)

def InsidePrefix (x : Path) (q m : Nat) : Prop :=
  ∀ i,i<q → -(m:Int)≤(x i).1 ∧ (x i).1≤(m:Int) ∧ -(m:Int)≤(x i).2 ∧ (x i).2≤(m:Int)

theorem prefix_inside (x : Path) (q : Nat) : ∃ m, InsidePrefix x q m := by
  obtain ⟨a,l⟩:=prefix_range x q
  obtain ⟨b,h⟩:=prefix_range (fun i => ((x i).2,(x i).1)) q
  refine ⟨a.natAbs+b.natAbs,?_⟩
  intro i hi
  have := l i hi
  have := h i hi
  dsimp at *
  omega

theorem first_span {x : Path} {q m t : Nat} {d : Int} {r s : Box}
    (prefixBound : InsidePrefix x q m)
    (here : Extent x t r) (before : Extent x (t-1) s)
    (near : s.east-s.west<d ∧ s.north-s.south<d)
    (away : (d≤r.east-r.west ∧ r.west< -(m:Int) ∧ (m:Int)<r.east) ∨
            (d≤r.north-r.south ∧ r.south< -(m:Int) ∧ (m:Int)<r.north)) :
    FirstSpan x q t d := by
  constructor
  · rcases away with h|h
    · obtain ⟨i,hi,pi⟩:=here.east
      obtain ⟨j,hj,pj⟩:=here.west
      refine ⟨i,j,?_,hi,?_,hj,Or.inl (by omega)⟩
      · by_cases e : i<q
        · have := prefixBound _ e
          omega
        · omega
      · by_cases e : j<q
        · have := prefixBound _ e
          omega
        · omega
    · obtain ⟨i,hi,pi⟩:=here.north
      obtain ⟨j,hj,pj⟩:=here.south
      refine ⟨i,j,?_,hi,?_,hj,Or.inr (Or.inr (Or.inl (by omega)))⟩
      · by_cases e : i<q
        · have := prefixBound _ e
          omega
        · omega
      · by_cases e : j<q
        · have := prefixBound _ e
          omega
        · omega
  · intro a b ha hb
    have first:=before.upper a (by omega)
    have second:=before.upper b (by omega)
    unfold Box.Inside at first second
    unfold Apart
    omega

def Together (x y : Path) (q p : Nat) : Prop :=
  ∀ i j d,Apart x (q+i) (q+j) d ↔ Apart y (p+i) (p+j) d

theorem Similar.together {x y : Path} (h : Similar x y) :
    ∃ q p,Together x y q p := by
  obtain ⟨q,p,e⟩:=h
  refine ⟨q,p,?_⟩
  intro i j d
  rcases e with same|swap
  · have ss:=same i j
    unfold sep at ss
    unfold Apart
    omega
  · have ss:=swap i j
    unfold sep at ss
    unfold Apart
    omega

theorem Together.cannot_precede {x y : Path} {q p t s : Nat} {d : Int}
    (e : Together x y q p) (h : FirstSpan x q t d) (g : FirstSpan y p s d) :
    s+q≤t+p := by
  obtain ⟨a,b,la,ua,lb,ub,hit⟩:=h.1
  have rel := e (a-q) (b-q) d
  rw [Nat.add_sub_of_le la,Nat.add_sub_of_le lb] at rel
  apply Classical.byContradiction
  intro early
  exact g.2 _ _ (by omega) (by omega) (rel.mp hit)

theorem Together.same_offset {x y : Path} {q p t s : Nat} {d : Int}
    (e : Together x y q p) (h : FirstSpan x q t d) (g : FirstSpan y p s d) :
    s+q=t+p := by
  have back : Together y x p q := fun i j u => (e i j u).symm
  exact Nat.le_antisymm (e.cannot_precede h g) (back.cannot_precede g h)

end StripMotion
#print axioms StripMotion.Together.same_offset

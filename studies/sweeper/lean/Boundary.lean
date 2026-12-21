import Ages
namespace Sweeper.Memory

/- A gap is a pair of consecutive visits whose second read needs memory. -/
def Gap (s : PSt) (a b : Nat) : Prop :=
  a < b ∧ colour s b ≠ 0 ∧ atSite s a = atSite s b ∧
    ∀ z, a < z → z < b → atSite s z ≠ atSite s b

theorem link_gap (s : PSt) (t d p : Nat) :
    Link s t d p ↔ 0 < p ∧ p ≤ t ∧ Gap s (t-p) (t+d) := by
  constructor
  · rintro ⟨⟨c,r⟩,hp,ht,same,b⟩
    refine ⟨hp,ht,by omega,c,same,?_⟩
    intro z l u
    by_cases f : t ≤ z
    · have k := r (z-t) (by omega)
      rwa [show t+(z-t)=z by omega] at k
    · have k := b (t-z) (by omega) (by omega)
      rwa [show t-(t-z)=z by omega] at k
  · rintro ⟨hp,ht,_,c,same,b⟩
    exact ⟨⟨c,fun j hj => b (t+j) (by omega) (by omega)⟩,hp,ht,same,
      fun j jl ju => b (t-j) (by omega) (by omega)⟩

theorem slide (s : PSt) (k t d p : Nat) (h : t < p) :
    Link s (k+t) d p ↔ Link s k (t+d) (p-t) := by
  rw [link_gap,link_gap,Nat.add_assoc,show k+t-p=k-(p-t) by omega]
  constructor <;> rintro ⟨_,l,g⟩ <;> exact ⟨by omega,by omega,g⟩

theorem uniquePast {s : PSt} {t d a b : Nat}
    (ha : Link s t d a) (hb : Link s t d b) : a=b := by
  by_cases h : a < b
  · exact False.elim (hb.2.2.2.2 a ha.2.1 h ha.2.2.2.1)
  by_cases k : b < a
  · exact False.elim (ha.2.2.2.2 b hb.2.1 k hb.2.2.2.1)
  omega

/- Finite evidence suffices. The age is bounded by the appropriate cut. -/
def Boundary : Prop := ∀ d, d < 63610 → ∀ p, p ≤ E →
  (Link real E d p ↔ Link prepared I d p)

theorem allLinks (e : Entry) (c : Boundary) (t d p : Nat) :
    Link real (E+t) d p ↔ Link prepared (I+t) d p := by
  by_cases b : 63610 ≤ t+d
  · exact matchLink e t d p b
  by_cases a : p ≤ t
  · exact within e t d p a
  rw [slide _ _ _ _ _ (by omega),slide prepared _ _ _ _ (by omega)]
  by_cases h : p-t ≤ E
  · exact c (t+d) (by omega) _ h
  have ie : I ≤ E := by decide
  constructor <;> intro l <;> have := l.2.2.1 <;> omega

end Sweeper.Memory
#print axioms Sweeper.Memory.allLinks

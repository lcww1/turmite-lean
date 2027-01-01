import Phase.Reveal
import Phase.Capacity
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}

variable {L R D : Patch} {K : Cell → ℤ → Prop} {V : Set Cell}

def side (V : Set Cell) (x : Cell) : ℤ := if x ∈ V then 1 else 0
def gradient (s : Rotor) (V : Set Cell) (c : Cell) := side V (lo s c) - side V (hi s c)
def flux (s : Rotor) (E : Patch) (f : Cell → ℤ) (V : Set Cell) :=
  ∑ c ∈ E, f c * gradient s V c
def separates (L R : Patch) (V : Set Cell) := (∀ x ∈ L, x ∈ V) ∧ ∀ y ∈ R, y ∉ V
def can (s : Rotor) (K : Cell → ℤ → Prop) (c u w : Cell) :=
  (u = lo s c ∧ w = hi s c ∧ K c 1) ∨ (u = hi s c ∧ w = lo s c ∧ K c (-1))

inductive Trail (s : Rotor) (E : Patch) (K : Cell → ℤ → Prop) (x : Cell) : Patch → Cell → Prop
  | start : Trail s E K x ∅ x
  | extend {D : Patch} {u w c : Cell} : Trail s E K x D u → c ∈ E → c ∉ D → can s K c u w →
      Trail s E K x (insert c D) w

theorem trailEnds (h : Trail s E K x D y) (a : c ∈ D) (b : z = lo s c ∨ z = hi s c) :
    ∃ B, Trail s E K x B z := by
  induction h with
  | start => simp at a
  | @extend D u w d t m n l ih =>
    rcases Finset.mem_insert.mp a with e|e
    · subst d
      have r : z = u ∨ z = w := by
        rcases l with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
        · exact b
        · exact b.symm
      rcases r with rfl|rfl
      · exact ⟨_,t⟩
      · exact ⟨_,.extend t m n l⟩
    exact ih e

theorem trailExists (h : ∀ V, separates L R V → ∃ c ∈ E, K c (gradient s V c) ∧ gradient s V c ≠ 0) :
    ∃ x ∈ L, ∃ y ∈ R, ∃ D, Trail s E K x D y := by
  let U : Set Cell := {u | ∃ x ∈ L, ∃ D, Trail s E K x D u}
  by_contra a
  have b : separates L R U := by
    refine ⟨fun x m => ⟨x,m,_,.start⟩,?_⟩
    rintro y d ⟨x,m,D,t⟩
    exact a ⟨x,m,y,d,D,t⟩
  obtain ⟨c,m,k,hc⟩ := h U b
  have r (u w : Cell) (e : can s K c u w) (j : u ∈ U) : w ∈ U := by
    obtain ⟨x,d,D,t⟩ := j
    refine ⟨x,d,?_⟩
    by_cases l : c ∈ D
    · exact trailEnds t l (by rcases e with g|g; exact .inr g.2.1;exact .inl g.2.1)
    exact ⟨_,.extend t m l e⟩
  by_cases i : lo s c ∈ U <;> by_cases j : hi s c ∈ U <;>
    simp [gradient,side,i,j] at k hc
  · exact j (r _ _ (.inl ⟨rfl,rfl,k⟩) i)
  · exact i (r _ _ (.inr ⟨rfl,rfl,k⟩) j)

theorem trailFlux (h : Trail s E K x D y) :
    D ⊆ E ∧ Net s D x y ∧ ∃ g : Cell → ℤ, (∀ d ∈ D, K d (g d)) ∧
      ∀ V, flux s D g V = side V x - side V y := by
  induction h with
  | start => exact ⟨Finset.empty_subset _,.self,fun _ => 0,by simp,by simp [flux]⟩
  | @extend D u w c t m n l ih =>
    obtain ⟨a,p,g,k,b⟩ := ih
    have i : link s c u w := by
      rcases l with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [link]
    have e : ∃ z, K c z ∧ ∀ V, z*gradient s V c = side V u - side V w := by
      rcases l with ⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩
      · exact ⟨1,e,by simp [gradient]⟩
      · exact ⟨-1,e,fun V => by unfold gradient;ring⟩
    obtain ⟨z,lk,ab⟩ := e
    let G := Function.update g c z
    have ne (d) (r : d ∈ D) : G d = g d :=
      Function.update_of_ne (show d ≠ c from fun e => n (e ▸ r)) _ _
    refine ⟨Finset.insert_subset m a,.step (liftNet (Finset.subset_insert _ _) p)
      (Finset.mem_insert_self _ _) i,G,?_,?_⟩
    · intro d q
      rcases Finset.mem_insert.mp q with rfl|r
      · simpa [G] using lk
      rw [ne d r]; exact k d r
    intro V
    have w : flux s D G V = flux s D g V :=
      Finset.sum_congr rfl fun d r => by rw [ne d r]
    rw [flux,Finset.sum_insert n,show G c = z by simp [G],ab]
    unfold flux at w
    rw [w]; change _ + flux s D g V = _;rw [b]
    ring

end
end TurmiteLean.Redraw.Probability.Phase

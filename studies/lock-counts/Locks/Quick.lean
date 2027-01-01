import Locks.Bits
import Locks.Average
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

open Paired
def Good (v : Word) (x : Mask) := weight v x ≠ 0 ∧ ∃ l, Key x l ∧ Clear l
def AnyKey (v : Word) (x : Mask) := weight v x ≠ 0 ∧ ∃ l, Key x l

theorem home_good (v : Word) : Good v ∅ :=
  ⟨by simp [weight_free],_,blank,by simp [Clear]⟩

theorem nextKey {x y} (k : AnyKey v x) (h : kernel v x y ≠ 0) : AnyKey v y := by
  obtain ⟨u,l,m⟩ := k
  obtain ⟨_,e,c⟩ := lift_arc m.1 u h
  exact ⟨(odd_change u h).1,_,update m e c⟩

theorem nextGood {x y z} (k : Good v x) (h : kernel v x y ≠ 0)
    (j : kernel v y z ≠ 0) : Good v z := by
  obtain ⟨u,l,m,a⟩ := k
  obtain ⟨r,e,C⟩ := lift_arc m.1 u h
  have t := update m e C
  have b := (odd_change u h).1
  obtain ⟨s,f,D⟩ := lift_arc t.1 b j
  refine ⟨(odd_change b j).1,_,update t f D,?_,?_⟩
  · simp only [Paired.mark,ind_true (show OnContour s home from ⟨0,rfl⟩),
      ind_true (show OnContour r home from ⟨0,rfl⟩)]
    have := a.1
    omega
  · obtain ⟨i,hi,_⟩ := D.midpoint
    have d := lit t f.1 D (D.only_exit.mpr hi) (.inr ⟨i,rfl⟩)
    have hr : OnContour r (exitPort i) := by
      by_contra miss
      rw [Paired.mark,ind_false miss,Nat.add_zero,a.2,Paired.mark,
        ind_true (show OnContour r home from ⟨0,rfl⟩)] at d
      have := a.1
      omega
    intro j
    have eq : OnContour s (exitPort j) ↔ OnContour r (exitPort j) := by
      rw [D.only_exit,C.only_exit,hi,C.only_exit.mp hr]
    simp only [Paired.mark,ind_congr eq]
    have := a.2 j
    omega

def nbr (r : Rotor) : Cell := (neighborX r,0)
def can (x : Mask) (r : Rotor) := ∀ s, ((0,0),s) ∈ x → s = r

theorem canExit {x} (k : Good v x) {z : Rotor} (_ok : can x z)
    {f : Tiles} (a : f ∈ fits x) (e : f (0,0) = z) :
    ∀ s, (nbr z,s) ∈ x → s = z := by
  obtain ⟨_,l,m,c⟩ := k
  let p : Position := (nbr z,Parity.turn z .north)
  have step : next f home = p := by
    cases z <;> simp [p,home,next,e,Parity.turn,Parity.turnRight,Parity.turnLeft,nbr,neighborX,neighbour]
  have b := (m.2 f a _ proper_home (by simp [home])).1
  rw [step,c.1] at b
  have hp : Proper p := step ▸ proper_next f proper_home
  intro s hs
  have g := a _ hs
  change f (nbr z) = s at g
  by_contra bad
  have d : next f (flip p) = exitPort (neighborX z) := by
    rw [← next_other_letter f (fun _ => z) p (show z ≠ f (nbr z) by rwa [g,ne_comm])]
    cases z <;> rfl
  have v1 := (m.2 f a _ (proper_flip hp) (by simp [p,EvenDilation.flip,nbr])).1
  rw [d,c.2] at v1
  exact ((m.2 _ a p hp (by simp [p,nbr])).2.mp (by change (nbr z,f (nbr z)) ∈ x; rwa [g]))
    (b.trans v1)

theorem forced {x : Mask} {f : Tiles} (a : f ∈ fits x) (g : Tiles) :
    force x f g ∈ fits x := by
  intro d hd
  simp [force,weave,Finset.mem_image_of_mem _ hd,a _ hd]

theorem chooseExit {x} (k : Good v x) {z} (ok : can x z)
    {f} (a : f ∈ fits x) : ∀ d ∈ x, d.1 = (0,0) ∨ d.1 = nbr z → d.2 = z := by
  let q := force x f (fun _ => z)
  have e : q (0,0) = z := by
    by_cases h : (0,0) ∈ x.image Prod.fst
    · obtain ⟨⟨c,s⟩,i,g⟩ := Finset.mem_image.mp h
      change c = (0,0) at g
      subst c
      exact (forced a _ _ i).trans (ok _ i)
    · simp [q,force,weave,h]
  rintro ⟨c,s⟩ i (h|h)
  · exact ok s (by rwa [← show c = (0,0) from h])
  · exact canExit k ok (forced a _) e s (by rwa [← show c = nbr z from h])

def dest (x : Mask) (z : Rotor) := x ∆ pairMask z
theorem quickEdge (V : Both v) {x} {z : Rotor} {f : Tiles} (a : f ∈ fits x)
    (ok : ∀ d ∈ x, d.1 = (0,0) ∨ d.1 = nbr z → d.2 = z) :
    weight v (pairMask z \ x) ≤ kernel v x (dest x z) := by
  rw [← fresh_draw V a]
  apply measure_mono
  intro g b
  rw [dest,change]
  apply single_arc
  intro d hd
  have M : d.1 = (0,0) ∨ d.1 = nbr z := by
    simp only [pairMask,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl <;> simp [nbr]
  have N : d.2 = z := by
    simp only [pairMask,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl <;> rfl
  by_cases h : d.1 ∈ x.image Prod.fst
  · obtain ⟨u,i,t⟩ := Finset.mem_image.mp h
    have e : u = d := Prod.ext t ((ok _ i (t.symm ▸ M)).trans N.symm)
    subst u
    exact forced a g _ i
  · have j : d ∉ x := fun i => h (Finset.mem_image_of_mem _ i)
    simpa [force,weave,h] using b _ (Finset.mem_sdiff.mpr ⟨hd,j⟩)

end
end TurmiteLean.Redraw.Probability.Locks

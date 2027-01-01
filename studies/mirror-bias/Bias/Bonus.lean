import Bias.Drift
import Bias.Prefix
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff

theorem halfChance (B : Balanced v) (z : Rotor) : chance v z = 1/2 := by
  have e : mass v {Rotor.left} = mass v {Rotor.right} := by rw [mass_single,mass_single,B]
  have a := balQ B
  unfold Locks.q low at a
  rw [e,min_self] at a
  cases z <;> simp [chance,e,a]

def bonus (V : Both v) (y : Mask) := if (0,0) ∈ y.image Prod.fst then 0 else predict V short y

theorem bonus01 (V : Both v) : UnitF (bonus V) := by
  intro y
  unfold bonus
  split
  · simp
  · exact upP V (sh01 y) y

theorem downCost (V : Both v) (B : Balanced v) {y : Mask} {r : Tiles} {z}
    (a : r ∈ fits y) (b : r (nbr z) = z) (h : (0,0) ∉ y.image Prod.fst) :
    (if (nbr z,z) ∈ y then (1:ℝ)/2 else 1/4) ≤ bonus V y := by
  have i := atPoint V (sh01 y) y (dest y z)
  rw [show short y (dest y z) = 1 from ite_eq_left ⟨z,rfl⟩,mul_one] at i
  rw [bonus,ite_eq_right h]
  refine le_trans ?_ i
  have ok : ∀ d ∈ y, d.1 = (0,0) ∨ d.1 = nbr z → d.2 = z := by
    intro d hd s
    rcases s with e|e
    · exact (h (e ▸ Finset.mem_image_of_mem Prod.fst hd)).elim
    rw [← a _ hd,e,b]
  have u : (fun _ => z : Tiles) ∈ fits (pairMask z \ y) := by
    intro d hd
    have j := (Finset.mem_sdiff.mp hd).1
    simp [pairMask] at j
    rcases j with rfl|rfl <;> rfl
  have p := ENNReal.toReal_mono (by rw [← atom V];exact measure_ne_top _ _)
    ((colour v u).trans (quickEdge V a ok))
  rw [ENNReal.toReal_pow,← show chance v z = (mass v {z}).toReal from rfl,halfChance B] at p
  apply le_trans _ p
  split
  next g =>
    have sub : pairMask z \ y ⊆ {((0,0),z)} := by
      intro d hd
      obtain ⟨j,k⟩ := Finset.mem_sdiff.mp hd
      rcases Finset.mem_insert.mp j with rfl|t
      · simp
      · exact (k (Finset.mem_singleton.mp t ▸ g)).elim
    simpa using (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (Finset.card_le_card sub))
  next =>
    have p : (pairMask z \ y).card ≤ 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (by cases z <;> simp [pairMask,neighborX])
    convert pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) p using 1
    norm_num

theorem adverse {x y t} {r s : Tiles} {z} (k : Locks.Good v x)
    (h : (0,0) ∉ x.image Prod.fst) (a : r ∈ event x y) (b : s ∈ event x t)
    (i : r (0,0) = other z) (j : s (0,0) = other z)
    (bad : r (nbr z) = other z) (good : s (nbr z) = z)
    (same : ∀ c, c ≠ nbr z → r c = s c) (d : (0,0) ∉ y.image Prod.fst) :
    (0,0) ∉ t.image Prod.fst ∧ (nbr z,z) ∈ t := by
  obtain ⟨f,g,C,D,e,u,v,w,l,m,p⟩ := joint k.2.choose_spec.1.1 a b (nbr z) (by simp [nbr]) same
  obtain ⟨dt,o,n⟩ := switchOther C D (l.trans i) (m.trans j) (v.trans bad) (w.trans good)
    p ((homeTwice C e h).mpr d)
  refine ⟨(homeTwice D u h).mp dt,?_⟩
  obtain ⟨_,q,A⟩ := arc_counts D.closed D.sym
  rw [q.unique u.2] at A
  have hp : Proper (sideIn z) := by
    cases z <;> simp [Proper,sideIn,nbr,neighborX,Parity.turn,Parity.turnLeft,Parity.turnRight]
  have H := (A (sideIn z).1 z).mpr ⟨by simp [sideIn,nbr], (w.trans good).symm,
    by rw [passes_two g hp,ind_true o,ind_false n]⟩
  rcases Finset.mem_symmDiff.mp H with H|H
  · have eq := bad.symm.trans (a.1 _ H.1)
    have ne : other z ≠ z := by cases z <;>decide
    exact (ne eq).elim
  · exact H.1

end
end TurmiteLean.Redraw.Probability.Bias

import Bias.Sides
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}
variable {m n : ℕ} {i j : ℤ} {a b d : Cell}

def alternating (m n : ℕ) (A : Patch) : Prop :=
  sideArm .right m n (fun z => -z.1) A ∧ sideArm .right m n (fun z => z.1) A ∧
  sideArm .left m n (fun z => -z.2) (squareE (n+1) \ A) ∧
  sideArm .left m n (fun z => z.2) (squareE (n+1) \ A)

theorem missFour (a b c d : Prop) :
    1 - (bit (¬a) + bit (¬b) + (bit (¬c) + bit (¬d))) ≤ bit (a ∧ b ∧ c ∧ d) := by
  unfold bit;split_ifs <;> norm_num
  all_goals tauto

theorem alternatingMean (hp : p ∈ Icc (0:ℝ) 1) (h : m ≤ n)
    (a : failure .right p (squareV m) (squareV n) < (1/8:ℝ)^4)
    (b : failure .left (1-p) (squareV m) (squareV n) < (1/8:ℝ)^4) :
    1/2 ≤ av p (squareE (n+1)) (fun A => bit (alternating m n A)) := by
  let E := squareE (n+1)
  let R := missed .right m n
  let L := missed .left m n
  let F := fun A => R (fun z => -z.1) A + R (fun z => z.1) A +
    (L (fun z => -z.2) (E \ A) + L (fun z => z.2) (E \ A))
  have r := sideBound hp h a
  have l := sideBound (p:=1-p) ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩ h b
  refine le_trans (b:=av p E (fun A => 1 - F A)) ?_ (avMono hp fun _ _ => missFour _ _ _ _)
  rw [avSub,avConst]
  unfold F
  rw [avAdd,avAdd,avAdd,avFlip,avFlip]
  unfold E L R
  linarith [r.1,r.2.1,l.2.2.1,l.2.2.2]

theorem commonScale (hp : 0 ≤ p) (hq : q < 1/2) (pq : p < q)
    (bad : ¬Discount p) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ n ≥ m, ∀ t ∈ Icc q (1/2:ℝ),
      1/2 ≤ av t (squareE (n+1)) (fun A => bit (alternating m n A)) := by
  have u : q ≤ 1 := by linarith
  obtain ⟨a,r⟩ := highArm hp u pq bad .right (by norm_num : (0:ℝ) < (1/8)^4)
  obtain ⟨b,l⟩ := highArm hp u pq bad .left (by norm_num : (0:ℝ) < (1/8)^4)
  refine ⟨a+b+2,by omega,?_⟩
  intro n h t g
  obtain ⟨i,j⟩ := g
  exact alternatingMean ⟨by linarith,by linarith⟩ h (r _ (by omega) t ⟨i,by linarith⟩ _)
    (l _ (by omega) (1-t) ⟨by linarith,by linarith⟩ _)

theorem alternatingSplit (a : 2 ≤ m) (b : m ≤ n) (h : alternating m n A) :
    ∃ x ∈ squareV m, ∃ y ∈ squareV m,
      Net .right (squareE m) x y ∧
      farNet .right (squareV n) x (A \ squareE m) ∧
      farNet .right (squareV n) y (A \ squareE m) ∧
      ¬Net .right ((A \ squareE m) ∩ squareE n) x y := by
  obtain ⟨⟨x,i,l,r,g⟩,⟨y,j,k,t,v⟩,⟨u,o,c,w,f⟩,⟨z,d,e,s,q⟩⟩ := h
  refine ⟨x,i,y,j,allInside (by omega) i j r t,g,v,?_⟩
  intro z₁
  have m₁ : x.1 = -(m:ℤ) := by change -x.1 = _ at l;omega
  have m₂ : u.2 = -(m:ℤ) := by change -u.2 = _ at c;omega
  exact dualBarrier (n:=n) ⟨i,j,m₁,k,r,t⟩ a b o d m₂ e w s
    (A:=(A \ squareE m) ∩ squareE n) Finset.inter_subset_right
    (Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2))
    (Finset.disjoint_left.mpr (fun _ h k => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp k).1).1)) Finset.sdiff_disjoint f q z₁

end
end TurmiteLean.Redraw.Probability.Bias

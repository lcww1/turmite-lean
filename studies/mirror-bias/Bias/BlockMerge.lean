import Bias.Components
import Bias.BlockInfluence
import Bias.Alternation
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

theorem armMerge (a : x ∈ squareV n) (b : y ∈ squareV n)
    (c : Net .right T x y) (_e : T ⊆ squareE (n+1))
    (f : farNet .right (squareV n) x (A \ T)) (g : farNet .right (squareV n) y (A \ T))
    (l : ¬Net .right ((A \ T) ∩ squareE (n+1)) x y) :
    1 ≤ openGain (benefit (fringe n)) T (A ∩ squareE (n+1)) := by
  obtain ⟨u,i,t⟩ := hitFringe a f
  obtain ⟨w,j,v⟩ := hitFringe b g
  have eq : (A ∩ squareE (n+1)) \ T = (A \ T) ∩ squareE (n+1) := by
    ext z;simp only [Finset.mem_inter,Finset.mem_sdiff];tauto
  have h : (A \ T) ∩ squareE (n+1) ⊆ (A ∩ squareE (n+1)) ∪ T := by
    rw [← eq];exact Finset.sdiff_subset.trans Finset.subset_union_left
  rw [openGain,eq]
  apply mergeGain h i j
  · exact fun z => l (appendNet t (appendNet z (reverseNet v)))
  · exact appendNet (liftNet h (reverseNet t))
      (appendNet (liftNet Finset.subset_union_right c) (liftNet h v))

theorem pullNet (r : Warp s s) (h : Net s (A.image r.tileMap) (r.pt x) (r.pt y)) :
    Net s A x y := by
  simpa [unwarp,Finset.image_image,Function.comp_def] using warpNet (unwarp r) h

variable {k : ℕ}

theorem translatedGain (h : 2 ≤ m) (b : m ≤ k) (r : Warp .right .right)
    (a : (squareV m).image r.pt ⊆ squareV n)
    (u : squareV n ⊆ (squareV k).image r.pt)
    (e : (squareE m).image r.tileMap ⊆ squareE (n+1))
    (d : squareE (n+1) ⊆ (squareE k).image r.tileMap)
    (alt : alternating m k A) :
    1 ≤ openGain (benefit (fringe n)) ((squareE m).image r.tileMap)
      (A.image r.tileMap ∩ squareE (n+1)) := by
  obtain ⟨x,i,y,j,c,f,g,l⟩ := alternatingSplit h b alt
  have v : A.image r.tileMap \ (squareE m).image r.tileMap =
      (A \ squareE m).image r.tileMap := (Finset.image_sdiff _ _ r.tileMap.injective).symm
  apply armMerge (a (Finset.mem_image_of_mem _ i)) (a (Finset.mem_image_of_mem _ j)) (warpNet r c) e
  · rw [v];exact farShrink u ((warpFar r).mpr f)
  · rw [v];exact farShrink u ((warpFar r).mpr g)
  · rw [v]
    intro t
    apply l
    apply pullNet r
    rw [Finset.image_inter _ _ r.tileMap.injective]
    exact liftNet (Finset.inter_subset_inter (Finset.Subset.refl _) d) t

theorem blockMean (hp : p ∈ Icc (0:ℝ) 1) (h : 2 ≤ m) (b : m ≤ k) (r : Warp .right .right)
    (a : (squareV m).image r.pt ⊆ squareV n)
    (u : squareV n ⊆ (squareV k).image r.pt)
    (e : (squareE m).image r.tileMap ⊆ squareE (n+1))
    (d : squareE (n+1) ⊆ (squareE k).image r.tileMap)
    (alt : 1/2 ≤ av p (squareE (k+1)) (fun A => bit (alternating m k A))) :
    1/2 ≤ av p (squareE (n+1)) (openGain (benefit (fringe n)) ((squareE m).image r.tileMap)) := by
  have z := d.trans (Finset.image_mono r.tileMap (edgeGrow (Nat.le_succ k)))
  rw [← avProject p z,avMap]
  refine alt.trans (avMono hp fun A _ => ?_)
  unfold bit
  split
  · exact translatedGain h b r a u e d ‹_›
  · exact gainPos (moreBenefit _) _ _

end
end TurmiteLean.Redraw.Probability.Bias

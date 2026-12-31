import MirrorProbability.Transport

/-! A local alternative to the finite cap graph. Two simultaneous
escapes at odd separation could be brought two columns closer by adding
a row. For adjacent ports a cap contradicts saturation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

namespace Strip

/-- A row can be prescribed finitely and the level above still has the
same law. This formulation avoids measurability assumptions on Robust. -/
theorem above {v : Word} (V : Both v) {P Q : Tiles → Prop} (m : MeasurableSet {x | Q x})
    (h : ∀ᵐ x ∂mix v, P x) (step : ∀ x, Robust P x → Q (liftRow x)) :
    ∀ᵐ x ∂mix v, Q x := by
  have a (b : Bool) : ∀ᵐ x ∂(plane v).map (paint b), Q (liftRow x) := by
    rw [ae_map_iff (p := fun x => Q (liftRow x)) (paint_meas b).aemeasurable ((up_mp v).measurable m)]
    exact (robust_paint V h b).mono fun x hx => step _ hx
  have eq := (up_mp v).map_eq
  have g : ∀ᵐ x ∂(mix v).map liftRow, Q x := by
    rw [ae_map_iff (up_mp v).measurable.aemeasurable m]
    exact ae_add_measure_iff.mpr ⟨a false,a true⟩
  rwa [eq] at g

theorem cap {y : Tiles} (i : ℤ) (a : y (i,0) = .left) (b : y (i+1,0) = .right) :
    Path y (low i) 2 (high (i+1)) := by
  have e : route y (low i) = ((i+1,0),.east) := by
    simp [route,low,raiseP,exitPort,a,Parity.turn,Parity.turnLeft,neighbour]
  have f : route y ((i+1,0),.east) = high (i+1) := by
    simp [route,high,raiseP,entry,b,other,Parity.turn,Parity.turnLeft,neighbour]
  exact .cons (by simp [low,raiseP,exitPort]) (by
    rw [e]; exact .cons (by simp) (by rw [f];exact .nil _))

theorem go_left {y : Tiles} (i : ℤ) (a : y (i,0) = .left) (b : y (i+1,0) = .left) :
    hit y (i+1) 2 i := by
  have e : route y (entry (i+1)) = ((i,0),.west) := by
    simp [route,entry,b,Parity.turn,Parity.turnLeft,neighbour]
  have f : route y ((i,0),.west) = high i := by
    simp [route,high,raiseP,entry,a,other,Parity.turn,Parity.turnRight,neighbour]
  exact Path.cons (by simp [entry]) (by
    rw [e]; exact .cons (by simp) (by rw [f];exact .nil _))

theorem go_right {y : Tiles} (j : ℤ) (a : y (j,0) = .right) (b : y (j-1,0) = .right) :
    hit y (j-1) 2 j := by
  have e : route y (entry (j-1)) = ((j,0),.east) := by
    simp [route,entry,b,Parity.turn,Parity.turnRight,neighbour]
  have f : route y ((j,0),.east) = high j := by
    simp [route,high,raiseP,entry,a,other,Parity.turn,Parity.turnLeft,neighbour]
  exact Path.cons (by simp [entry]) (by
    rw [e]; exact .cons (by simp) (by rw [f];exact .nil _))

theorem keep_upper {x y : Tiles} (same : ∀ c : Cell, 0 < c.2 → y c = x c)
    (k : ℤ) (g : Esc (liftRow x) k) : Esc (liftRow y) k := by
  have keep (p : Position) (hp : 0 ≤ p.1.2) :
      route (liftRow y) p = route (liftRow x) p := by
    have f : liftRow y p.1 = liftRow x p.1 := by
      exact same _ (by dsimp;omega)
    simp only [route,f]
  have path {p q : Position} {n : ℕ} (e : Path (liftRow y) p n q) : Path (liftRow x) p n q := by
    induction e with
    | nil => exact .nil _
    | cons up _ ih => exact .cons up (by rw [← keep _ up];exact ih)
  rintro ⟨j,n,t⟩
  exact g ⟨j,n,path t⟩

theorem no_neighbours {x : Tiles}
    (h : Robust (fun y => ∀ j, Esc (liftRow y) j → ∃ i, feeds y i j) x)
    (i : ℤ) (a : Esc (liftRow x) i) (b : Esc (liftRow x) (i+1)) : False := by
  let y := fun c : Cell =>
    if c = (i,0) then Rotor.left else if c = (i+1,0) then Rotor.right else x c
  have tr := keep_upper (x := x) (y := y) (by
    intro c hc
    have t : c ≠ (i,0) := by rintro rfl;simp at hc
    have u : c ≠ (i+1,0) := by rintro rfl;simp at hc
    simp [y,t,u])
  have ok := h [(i,0),(i+1,0)] y (by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hc
    simp [y,hc.1,hc.2])
  obtain ⟨z,n,t⟩ := ok i (tr i a)
  have e := cap (y := y) i (by simp [y]) (by simp [y])
  exact esc_up (tr _ b) (outside_tail e ⟨n,z,hit_back t⟩)

def Exclude (n : ℕ) (x : Tiles) := ∀ i j : ℤ, j-i = 2*(n:ℤ)+1 → ¬(Esc x i ∧ Esc x j)

theorem exclude_meas (n : ℕ) : MeasurableSet {x | Exclude n x} := by
  simp only [Exclude,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact ((esc_meas i).inter (esc_meas j)).compl

theorem step_down {n : ℕ} {x : Tiles} (h : Robust (Exclude n) x) :
    Exclude (n+1) (liftRow x) := by
  rintro i j gap ⟨a,b⟩
  let S : List Cell := [(i,0),(i+1,0),(j-1,0),(j,0)]
  let y := fun c : Cell =>
    if c ∈ S then (if c.1 ≤ i+1 then Rotor.left else Rotor.right) else x c
  have tr := keep_upper (x := x) (y := y) (by
    intro c hc
    have q : c ∉ S := by
      simp only [S,List.mem_cons,List.not_mem_nil]
      rintro (rfl|rfl|rfl|rfl|bad) <;> simp_all
    simp [y,q])
  have l : hit y (i+1) 2 i := go_left i (by simp [y,S]) (by simp [y,S])
  have r : hit y (j-1) 2 j :=
    go_right j (by simp [y,S,show ¬j ≤ i+1 by omega])
      (by simp [y,S,show ¬j-1 ≤ i+1 by omega])
  apply h S y (by intro c hc;simp [y,hc]) (i+1) (j-1) (by omega)
  exact ⟨(esc_iff _ _).mpr (fun out => esc_up (tr _ a) (outside_tail l out)),
    (esc_iff _ _).mpr (fun out => esc_up (tr _ b) (outside_tail r out))⟩

theorem separated_escapes {v : Word} (V : Both v) (n : ℕ) :
    ∀ᵐ x ∂mix v, Exclude n x := by
  induction n with
  | zero =>
    apply above V (exclude_meas 0) (onto v)
    rintro x h i j e ⟨a,b⟩
    rw [show j = i+1 by omega] at b
    exact no_neighbours h i a b
  | succ n ih =>
    exact above V (exclude_meas _) ih (fun _ h => step_down h)

theorem one_parity {v : Word} (V : Both v) :
    ∀ᵐ x ∂mix v, ∀ i j, Esc x i → Esc x j → i%2 = j%2 := by
  have h : ∀ᵐ x ∂mix v, ∀ n, Exclude n x := ae_all_iff.mpr (separated_escapes V)
  filter_upwards [h] with x hx i j a b
  by_contra ne
  rcases le_total i j with u | u
  · exact hx ((j-i).toNat/2) i j (by omega) ⟨a,b⟩
  · exact hx ((i-j).toNat/2) j i (by omega) ⟨b,a⟩

end Strip

end
end TurmiteLean.Redraw.Probability.Ports

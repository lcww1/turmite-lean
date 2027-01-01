import Phase.Lap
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


variable {X : Mask} {g : Tiles}

/-- Include the fresh coordinate even on a forced read. This harmless
padding makes the cylinders rectangular and still costs at most one
coordinate per upper step. -/
def ticket (X : Mask) (g : Tiles) :=
  let f := board X g
  pins g ((Finset.range (spanOf f)).image fun i => (path f i).1)

theorem ticketOwn (X : Mask) (g : Tiles) : g ∈ fits (ticket X g) := own _ _

theorem followWalk {R : Position} {Y : Mask} (a : Walk f R Y)
    (h : ∀ i, (∀ j ≤ i, 0 ≤ (follow f R j).1.2) → g (follow f R i).1 = f (follow f R i).1) :
    Walk g R Y := by
  induction a with
  | stop u => exact .stop u
  | @step p z b w ih =>
    have d : g p.1 = f p.1 := h 0 (by intro j l;rw [Nat.eq_zero_of_le_zero l];exact b)
    have m : next g p = next f p := by simp [next,d]
    rw [← d]
    apply Walk.step b
    rw [m]
    apply ih
    intro i e
    have r (j : ℕ) : follow f p (j+1) = follow f (next f p) j := by
      rw [Nat.add_comm,follow_add];rfl
    rw [← r]
    apply h
    rintro (_|j) l
    · exact b
    · rw [r]; exact e j (by omega)

theorem ticketSame (a : board X f ∈ event X (advance X f)) (b : g ∈ fits (ticket X f)) :
    board X g ∈ event X (advance X g) ∧ advance X g = advance X f ∧
    spanOf (board X g) = spanOf (board X f) ∧ ticket X g = ticket X f := by
  let R := board X f
  let S := board X g
  have z := (validArc a.2).1
  have c (i) (d : i < spanOf R) : g (path R i).1 = f (path R i).1 :=
    b _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr d)))
  have q (i) (d : i < spanOf R) : S (path R i).1 = R (path R i).1 := by
    change board X g (path R i).1 = board X f (path R i).1
    simp only [Bias.board,force,weave,c i d]
  have p : S ∈ event X (advance X f) := by
    constructor
    · intro e h
      have m : e.1 ∈ X.image Prod.fst := Finset.mem_image_of_mem _ h
      have := a.1 e h
      simpa [S,Bias.board,force,weave,m] using this
    · apply followWalk a.2
      intro i h
      exact q i (lt_of_not_ge fun w => (not_lt_of_ge (h _ w)) z.stop)
  have j : advance X g = advance X f := Bias.actual p
  have w := track (r:=R) (s:=S) q
  have y : Ended S (spanOf R) := by
    constructor
    · intro i d;unfold path;rw [w i d.le];exact z.top i d
    · unfold path;rw [w _ le_rfl];exact z.stop
  have e := spanEq y
  refine ⟨by rw [j];exact p,j,e,?_⟩
  change pins g ((Finset.range (spanOf S)).image fun i => (path S i).1) =
    pins f ((Finset.range (spanOf R)).image fun i => (path R i).1)
  rw [e,pins,pins,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro i d
  have v := Finset.mem_range.mp d
  dsimp only [path,Function.comp_apply]
  rw [w i v.le]
  exact Prod.ext rfl (c i v)

def tickets : ℕ → Mask → Weather → List Mask
  | 0,_,_ => []
  | k+1,X,w => ticket X (w 0) :: tickets k (advance X (w 0)) (rest w)

def legal : ℕ → Mask → Weather → Prop
  | 0,_,_ => True
  | k+1,X,w => board X (w 0) ∈ event X (advance X (w 0)) ∧ legal k (advance X (w 0)) (rest w)

def cylinder : List Mask → Set Weather
  | [] => univ
  | D::t => {w | w 0 ∈ fits D ∧ rest w ∈ cylinder t}

theorem selfTicket (k : ℕ) (X : Mask) (w : Weather) : w ∈ cylinder (tickets k X w) := by
  induction k generalizing X w with
  | zero => exact mem_univ _
  | succ k ih => exact ⟨ticketOwn _ _,ih _ _⟩

theorem recover {w u : Weather} (h : legal k X w) (j : u ∈ cylinder (tickets k X w)) :
    legal k X u ∧ tickets k X u = tickets k X w ∧ elapsed k X u = elapsed k X w ∧
    ∀ i < k, lap i X u = lap i X w := by
  induction k generalizing X w u with
  | zero => simp [legal,tickets,elapsed]
  | succ k ih =>
    rw [legal] at h
    rw [tickets,cylinder] at j
    obtain ⟨e,d,r,m⟩ := ticketSame h.1 j.1
    obtain ⟨a,b,c,z⟩ := ih h.2 j.2
    refine ⟨by rw [legal,d];exact ⟨by rwa [← d],a⟩,by rw [tickets,tickets,d,m,b],
      by rw [elapsed,elapsed,d,r,c],?_⟩
    rintro (_|i) l
    · rw [lap,lap,r]
    · rw [lap,lap,d];exact z i (by omega)

end
end TurmiteLean.Redraw.Probability.Phase

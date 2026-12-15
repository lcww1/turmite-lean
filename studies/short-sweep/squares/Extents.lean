import Asymptotics

/-!
# Exact bounding rectangles

Use a stronger mask until the chosen corner. Completed blocks and the
initial approach are covered by the outer bound of the preceding lap.
-/
namespace StripMotion
open StripGeometry

structure Box where
  west : Int
  east : Int
  south : Int
  north : Int

def Box.Inside (b : Box) (z : Cell) : Prop :=
  b.west≤z.1 ∧ z.1≤b.east ∧ b.south≤z.2 ∧ z.2≤b.north
instance (b : Box) (z : Cell) : Decidable (b.Inside z) := by unfold Box.Inside;infer_instance

def Box.widen (b : Box) (s : Int) : Box := ⟨b.west-s,b.east+s,b.south-s,b.north+s⟩
def Box.width (b : Box) : Nat := (b.east-b.west+1).toNat
def Box.height (b : Box) : Nat := (b.north-b.south+1).toNat
def Box.size (b : Box) := b.width*b.height

structure Extent (x : Path) (t : Nat) (b : Box) : Prop where
  upper : ∀ i,i≤t → b.Inside (x i)
  west : ∃ i,i≤t ∧ (x i).1=b.west
  east : ∃ i,i≤t ∧ (x i).1=b.east
  south : ∃ i,i≤t ∧ (x i).2=b.south
  north : ∃ i,i≤t ∧ (x i).2=b.north

def Band.tight (b : Band) (r : Box) : Band :=
  { b with mask := fun z => b.mask z && decide (r.Inside z) }

theorem Band.tight_of (b : Band) {r : Box} {z : Cell} (h : (b.tight r).P z) :
    b.P z ∧ r.Inside z := by
  simp only [P,keep,tight,Bool.and_eq_true] at *
  exact ⟨⟨h.1,h.2.1⟩,of_decide_eq_true h.2.2⟩

theorem axis_range {x y s c : Int} {n : Nat} (h : Axis s c n x y) (pos : 0<s) :
    x-span s n ≤ y ∧ y ≤ x+span s n := by
  have := span_pos pos n
  rcases h with h|h|⟨_,_,k,le,eq⟩
  · omega
  · omega
  · have := span_pos pos k
    have := span_le pos le
    omega

theorem Box.widen_stretch {r : Box} {z y : Cell} {p : Plan} {n : Nat}
    (h : r.Inside z) (stretch : p.Stretch n n z y) :
    (r.widen (span p.step n)).Inside y := by
  have := axis_range stretch.1 p.pos
  have := axis_range stretch.2 p.pos
  simp only [Inside,widen] at *
  omega

theorem path_raw (w : Word) (t : Nat) :
    pathOf w t=(run (raw w.cyclic) blankWalk t).head.loc := by
  have eq:=w.run_project blankWalk t
  rw [project_blankWalk] at eq
  unfold pathOf
  rw [←eq]
  rfl

namespace Certificate
variable {w : Word} {p : Plan} (f : Certificate p (raw w.cyclic)) {T d : Nat}

theorem past_bound (hit : f.Arrived T) (zero : f.blank=0) {n t : Nat}
    (high : t<T+f.clock 0 0 (n+1)) :
    ¬p.Beyond n n f.margin (pathOf w t) := by
  by_cases early : t<T
  · intro outside
    have := span_pos p.pos n
    have far : p.Exterior f.margin (pathOf w t) := by
      unfold Plan.Beyond at outside
      unfold Plan.Exterior
      omega
    have seen := (raw_seen w.cyclic T (pathOf w t)).mpr ⟨t,early,(path_raw w t).symm⟩
    rw [hit.approach,hit.outside _ far,zero] at seen
    contradiction
  · obtain ⟨m,lo,hi⟩:=f.index 0 0 (t-T)
    have le : m≤n := by
      apply Classical.byContradiction
      intro bad
      have := f.clock_increases 0 0 (show n+1≤m by omega)
      omega
    have ready := f.iterate 0 0 _ (f.original hit.outside) m
    simp only [Nat.zero_add] at ready
    have pass := (f.block _ _ _ ready).2
    rw [clock,Nat.zero_add] at hi
    obtain ⟨z,hz,stretch⟩:=pass (t-T-f.clock 0 0 m) (by omega)
    rw [←run_add,Nat.add_sub_of_le lo] at stretch
    have inside : ¬p.Beyond m m f.margin (pathOf w t) := by
      unfold pathOf
      rw [show t=T+(t-T) by omega,f.follow hit]
      exact fun bad => f.inside z hz ((p.outward2 f.nonnegative stretch).mpr bad)
    have := span_le p.pos le
    unfold Plan.Beyond at *
    omega

theorem partial_bound (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    {z : State Nat} {u : Corner} {time : Duration} {Q : Cell → Prop} {r : Box}
    (subset : ∀ z,Q z → f.P z ∧ r.Inside z)
    (part : Checked p Q (raw w.cyclic) f.corner f.entrance u z time)
    {j t : Nat} (lo : T+ticks d j≤t) (hi : t<T+(ticks d j+time j j)) :
    (r.widen (span p.step j)).Inside (pathOf w t) := by
  have ready := f.iterate 0 0 _ (f.original hit.outside) j
  simp only [Nat.zero_add,f.clocks hd law] at ready
  have align : Aligned p Q j j f.corner f.entrance (run (raw w.cyclic) f.entrance (ticks d j)) :=
    ⟨ready.1.1,fun y hy => ready.1.2 y (subset y hy).1⟩
  have pass := (part.transport (fun y hy => f.outside _ (subset y hy).1) align).2
  obtain ⟨v,hv,stretch⟩ := pass (t-T-ticks d j) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at stretch
  unfold pathOf
  rw [show t=T+(t-T) by omega,f.follow hit]
  exact Box.widen_stretch (subset _ hv).2 stretch

theorem touches (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    {z : State Nat} {u : Corner} {time : Duration}
    (part : Checked p f.P (raw w.cyclic) f.corner f.entrance u z time)
    (coord : Cell → Int) (j : Nat) {t : Nat} {v : Int}
    (le : T+(ticks d j+time j j) ≤ t)
    (eq : coord (z.head.shift (u.shift p j j)).loc = v) :
    ∃ i,i≤t ∧ coord (pathOf w i)=v := by
  refine ⟨_,le,?_⟩
  unfold pathOf
  rw [f.marker hit hd law part j]
  exact eq

end Certificate
end StripMotion
#print axioms StripMotion.Certificate.partial_bound

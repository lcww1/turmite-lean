import Extents

/-!
# Bounding-box fill at all times

Inclusive side lengths differ by at most six once the joins begin.
The number of missing sites divided by box area tends to zero.
-/
namespace StripMotion
open StripGeometry

theorem largest (f : Nat → Int) (t : Nat) : ∃ i,i≤t ∧ ∀ j,j≤t → f j≤f i := by
  induction t with
  | zero => exact ⟨0,by omega,by intro j h;rw [show j=0 by omega];omega⟩
  | succ t ih =>
    obtain ⟨i,le,peak⟩:=ih
    by_cases h : f (t+1) ≤ f i
    · refine ⟨i,by omega,?_⟩
      intro j lt
      by_cases e : j=t+1
      · rw [e];exact h
      · exact peak _ (by omega)
    · refine ⟨t+1,by omega,?_⟩
      intro j lt
      by_cases e : j=t+1
      · rw [e];omega
      · have := peak j (by omega)
        omega

theorem extent_exists (x : Path) (t : Nat) : ∃ b, Extent x t b := by
  obtain ⟨l,hl,west⟩:=largest (fun i => -(x i).1) t
  obtain ⟨r,hr,east⟩:=largest (fun i => (x i).1) t
  obtain ⟨d,hd,south⟩:=largest (fun i => -(x i).2) t
  obtain ⟨u,hu,north⟩:=largest (fun i => (x i).2) t
  refine ⟨⟨(x l).1,(x r).1,(x d).2,(x u).2⟩,?_,⟨l,hl,rfl⟩,⟨r,hr,rfl⟩,⟨d,hd,rfl⟩,⟨u,hu,rfl⟩⟩
  intro i hi
  have h:=west i hi
  have g:=south i hi
  exact ⟨by dsimp at *;omega,east i hi,by dsimp at *;omega,north i hi⟩

theorem Extent.mono {x : Path} {s t : Nat} {b c : Box}
    (h : Extent x s b) (g : Extent x t c) (le : s≤t) :
    b.width≤c.width ∧ b.height≤c.height ∧ b.size≤c.size := by
  obtain ⟨l,hl,el⟩:=h.west
  obtain ⟨r,hr,er⟩:=h.east
  obtain ⟨d,hd,ed⟩:=h.south
  obtain ⟨u,hu,eu⟩:=h.north
  have left := (g.upper l (by omega)).1
  have right := (g.upper r (by omega)).2.1
  have low := (g.upper d (by omega)).2.2.1
  have high := (g.upper u (by omega)).2.2.2
  have bw : b.width≤c.width := by unfold Box.width;omega
  have bh : b.height≤c.height := by unfold Box.height;omega
  exact ⟨bw,bh,Nat.mul_le_mul bw bh⟩

theorem distinct_fit {xs ys : List Cell} (unique : xs.Nodup) (sub : ∀ z,z∈xs → z∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨new,rest⟩:=List.nodup_cons.mp unique
    obtain ⟨ls,rs,eq⟩:=List.mem_iff_append.mp (sub x (by simp))
    subst ys
    have tight : ∀ z,z∈xs → z∈ls++rs := by
      intro z hz
      have ne : z≠x := fun e => new (e ▸ hz)
      have h:=sub z (by simp [hz])
      simpa [ne] using h
    have := ih rest tight
    simp at *
    omega

def Box.panel (r : Box) : Panel := ⟨r.west,r.south,r.width,r.height⟩

theorem Box.count (r : Box) : r.panel.cells.length = r.size := by
  simp only [Panel.cells,List.length_flatMap,List.length_map,List.length_range]
  rw [show (fun _ : Nat => r.panel.width) = Function.const Nat r.panel.width from rfl,
    List.map_const,List.sum_replicate_nat,List.length_range]
  exact Nat.mul_comm _ _

theorem Extent.area_le {w : Word} {t : Nat} {b : Box} (bound : Extent (pathOf w) t b) :
    Area w t≤b.size := by
  obtain ⟨xs,nd,len,seen⟩:=area_cardinality w t
  rw [←len,←b.count]
  refine distinct_fit nd ?_
  intro z hz
  obtain ⟨i,hi,rfl⟩:=(seen z).mp hz
  have here:=bound.upper i hi
  apply Panel.covers
  simp only [Panel.Inside,Box.panel,Box.width,Box.height]
  unfold Box.Inside at here
  omega

def DenseSquare (w : Word) : Prop :=
  ∀ m : Nat, ∃ T : Nat, 0<T ∧ ∀ t,T≤t → ∃ b,
    Extent (pathOf w) t b ∧ Area w t ≤ b.size ∧
    m*(b.size-Area w t) ≤ b.size ∧ b.width ≤ b.height+6 ∧
    b.height ≤ b.width+6 ∧ m≤b.width ∧ m≤b.height

namespace Certificate

theorem dense {w : Word} {T B : Nat} {boxes : Nat → Box}
    (ht : 0<T) (hb : 64769≤B)
    (exactCount : ∀ k, Area w (T+ticks 16316 k)=B+2036*k+16*k*k)
    (bounds : ∀ k, Extent (pathOf w) (T+ticks 16316 k) (boxes k))
    (sizes : ∀ k, 255+4*k≤(boxes k).width ∧ (boxes k).width≤257+4*k ∧
                  255+4*k≤(boxes k).height ∧ (boxes k).height≤257+4*k) :
    DenseSquare w := by
  intro m
  let d := 4000*m
  refine ⟨T+ticks 16316 d,by omega,?_⟩
  intro t after
  have high : 128≤16316 := by decide
  obtain ⟨k,lower,upper⟩ := ticks_index 16316 high (t-T)
  have large : d≤k := by
    apply Classical.byContradiction
    intro bad
    have := ticks_mono high (show k+1≤d by omega)
    omega
  obtain ⟨b,h⟩ := extent_exists (pathOf w) t
  have left := (bounds k).mono h (by omega)
  have right := h.mono (bounds (k+1)) (by omega)
  have ls := sizes k
  have rs := sizes (k+1)
  unfold d at large
  refine ⟨b,h,h.area_le,?_,by omega,by omega,by omega,by omega⟩
  have count := area_mono w (show T+ticks 16316 k≤t by omega)
  rw [exactCount] at count
  have hi : b.size ≤ (261+4*k)*(261+4*k) := Nat.mul_le_mul (by omega) (by omega)
  have lo : k*(k+1) ≤ b.size := Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_trans _ lo
  apply Nat.le_trans _ (Nat.mul_le_mul_right (k+1) large)
  rw [Nat.mul_comm 4000 m,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have eq : (261+4*k)*(261+4*k)=68121+2088*k+16*k*k := by grind
  rw [eq] at hi
  omega

end Certificate
end StripMotion
#print axioms StripMotion.Certificate.dense

import Escape
import Home
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {v : Word}

open Paired
def Up (x : Mask) := ∀ d ∈ x, 0 ≤ d.1.2
def Key (x : Mask) (l : Book) :=
  Up x ∧ ∀ f ∈ fits x, ∀ p : Position, Proper p → 0 ≤ p.1.2 →
    l (next f p)%2 = l p%2 ∧
    ((p.1,f p.1) ∈ x ↔ l p%2 ≠ l (flip p)%2)

theorem blank : Key ∅ (fun _ => 0) := by simp [Key,Up]

theorem realize {x : Mask} {f : Tiles} (u : Up x) (a : f ∈ fits x) :
    ∃ r ∈ fits x, Circuit (follow r home) 0 (period r) r := by
  let s := x.image Prod.fst
  let r : Tiles := fun c => if upper c ∈ s then f (upper c) else .right
  have hr : r ∈ fits x := by
    intro d hd
    have h : upper d.1 = d.1 := ite_eq_left (u d hd)
    simpa [r,h,show d.1 ∈ s from Finset.mem_image_of_mem _ hd] using a d hd
  have sym : ∀ c, r (mirror c) = r c := by simp [r,upper_mirror]
  have ext (c : Cell) (h : c ∉ (s ∪ s.image mirror).toList) : r c = .right := by
    apply ite_eq_right
    intro e
    apply h
    rw [Finset.mem_toList,Finset.mem_union]
    unfold upper at e
    split at e
    · exact .inl e
    · exact .inr (Finset.mem_image.mpr ⟨_,e,mirror_twice _⟩)
  obtain ⟨i,j,k⟩ := period_spec (contour_closes r _ _ ext home)
  exact ⟨r,hr,⟨i,j,k⟩,sym,by simp⟩

theorem local_up {f : Tiles} {p z} (h : Walk f p z) :
    ∃ d : Mask, Up d ∧ f ∈ fits d ∧ ∀ g ∈ fits d, Walk g p z := by
  induction h with
  | stop a => exact ⟨∅,by simp [Up],by simp [fits],fun _ _ => .stop a⟩
  | @step p z a _ ih =>
    obtain ⟨d,u,b,c⟩ := ih
    refine ⟨insert (p.1,f p.1) d,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact a
      · exact u _ h
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · rfl
      · exact b _ h
    · intro g hg
      have e : g p.1 = f p.1 := hg _ (Finset.mem_insert_self _ _)
      have m : next g p = next f p := by simp [next,e]
      rw [← e]
      apply Walk.step a
      rw [m]
      exact c g (fun _ hi => hg _ (Finset.mem_insert_of_mem hi))

theorem lift_arc {x y} (u : Up x) (w : weight v x ≠ 0) (a : kernel v x y ≠ 0) :
    ∃ r ∈ event x y, Circuit (follow r home) 0 (period r) r := by
  have t := mul_ne_zero w a
  rw [flux] at t
  obtain ⟨f,b,h⟩ := nonempty_of_measure_ne_zero t
  obtain ⟨d,e,j,k⟩ := local_up h
  obtain ⟨r,i,g⟩ := realize (x := x ∪ d) (f := f)
    (by intro c hc;exact (Finset.mem_union.mp hc).elim (u c) (e c))
    (by intro c hc;exact (Finset.mem_union.mp hc).elim (b c) (j c))
  exact ⟨r,⟨fun _ hx => i _ (Finset.mem_union_left _ hx),
    k _ (fun _ hd => i _ (Finset.mem_union_right _ hd))⟩,g⟩

theorem update {x y : Mask} {l : Book} {r : Tiles} (k : Key x l)
    (e : r ∈ event x y) (C : Circuit (follow r home) 0 (period r) r) : Key y (Paired.mark l r) := by
  obtain ⟨z,b,d⟩ := arc_counts C.closed C.sym
  rw [b.unique e.2] at d
  have up : Up y := by
    rintro ⟨c,s⟩ h
    by_cases a : (c,s) ∈ x
    · exact k.1 _ a
    · exact ((d c s).mp (Finset.mem_symmDiff.mpr (.inr ⟨h,a⟩))).1
  have bits (p : Position) (hp : Proper p) (h : 0 ≤ p.1.2) :
      (p.1,r p.1) ∈ y ↔ Paired.mark l r p%2 ≠ Paired.mark l r (flip p)%2 := by
    have m := (k.2 r e.1 p hp h).2
    have a := d p.1 (r p.1)
    rw [Finset.mem_symmDiff,passes_two r hp] at a
    unfold Paired.mark
    have := ind_le (OnContour r p)
    have := ind_le (OnContour r (flip p))
    simp only [h,true_and] at a
    grind
  have along (p : Position) (hp : Proper p) (h : 0 ≤ p.1.2) :
      Paired.mark l r (next r p)%2 = Paired.mark l r p%2 := by
    have := (k.2 r e.1 p hp h).1
    simp only [Paired.mark,ind_congr C.closed.on_next]
    omega
  refine ⟨up,?_⟩
  intro f hf p hp h
  by_cases w : f p.1 = r p.1
  · exact ⟨by simpa [next,w] using along p hp h,by rw [w,bits p hp h]⟩
  have m : (p.1,r p.1) ∉ y := fun a => w (hf _ a)
  have n : (p.1,f p.1) ∉ y := fun a => w (matching e _ a).symm
  have eq := not_not.mp (mt (bits p hp h).mpr m)
  exact ⟨by rw [next_other_letter r f p w,along _ (proper_flip hp) h,eq],by simp [n,eq]⟩

theorem lit {x : Mask} {l : Book} {r : Tiles} (k : Key x l) (a : r ∈ fits x)
    {n : ℕ} (C : Circuit (follow r home) 0 n r)
    {p : Position} (onC : OnContour r p) (bot : 0 ≤ p.1.2 ∨ ∃ j, p = exitPort j) :
    l p % 2 = l home % 2 := by
  obtain ⟨i,h,e⟩ := C.closed.index onC
  have le : i ≤ n/2 := by
    rcases bot with u|⟨j,rfl⟩
    · exact ((upperIff C.closed C.sym h).mp (e.symm ▸ u)).le
    · have := C.closed.distinct h (by have := C.closed.positive;omega : n/2 < n)
        (e.trans (C.only_exit.mp onC).symm)
      omega
  rw [← e]
  clear e h
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (k.2 r a _ (proper_follow _ i) (firstHalf C.closed C.sym (by omega))).1.trans
      (ih (by omega))

theorem solid {x : Mask} {l : Book} (k : Key x l) {r g : Tiles} {z : Mask}
    (a : r ∈ fits x) (b : Walk r home z) (C : Circuit (follow r home) 0 (period r) r)
    (same : ∀ c, 0 ≤ c.2 → r c ≠ g c → (c,r c) ∈ x ∧ (c,r c) ∉ z) : Walk g home z := by
  obtain ⟨m,w,D⟩ := arc_counts C.closed C.sym
  rw [w.unique b] at D
  have move {p : Position} (hp : Proper p) (pos : 0 ≤ p.1.2) (onC : OnContour r p) :
      g p.1 = r p.1 := by
    by_contra h
    obtain ⟨m1,m2⟩ := same _ pos (Ne.symm h)
    have diff := (k.2 _ a p hp pos).2.mp m1
    have no : ¬OnContour r (flip p) := fun t =>
      diff ((lit k a C onC (.inl pos)).trans (lit k a C t (.inl pos)).symm)
    apply m2
    exact (D _ _).mpr ⟨pos,rfl,by rw [passes_two r hp,ind_true onC,ind_false no]⟩
  have changeWalk (p z) (w : Walk r p z) (hp : Proper p) (o : OnContour r p) :
      Walk g p z := by
    induction w with
    | stop h => exact .stop h
    | @step p z h _ ih =>
      have e := move hp h o
      rw [← e]
      exact prepend (q := next r p) (by simp [next,e]) h
        (ih (proper_next _ hp) (C.closed.on_next.mpr o))
  exact changeWalk _ _ b proper_home ⟨0,rfl⟩

end
end TurmiteLean.Redraw.Probability.Locks

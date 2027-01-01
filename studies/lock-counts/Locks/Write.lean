import Locks.Gate
import Locks.Mass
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
def compatible (x : Mask) (n : ℕ) := ∃ f, f ∈ fits x ∧ f ∈ fits (square n)
def bad (n : ℕ) (x : Mask) := x.filter fun d => d.2 ≠ Home.plan n .right d.1

theorem prepare (x : Mask) (n : ℕ) (u : Up x) (ok : compatible x n) :
    ∃ r ∈ fits x, r ∈ fits (square n) ∧ Circuit (follow r home) 0 (period r) r ∧
    ∀ c : Cell, 0 ≤ c.2 → r c ≠ Home.plan n .right c → (c,r c) ∈ x := by
  obtain ⟨f,a,b⟩ := ok
  let r : Tiles := fun c => force x f (Home.plan n .right) (upper c)
  have eq (c : Cell) (h : 0 ≤ c.2) : r c =
      if c ∈ x.image Prod.fst then f c else Home.plan n .right c := by
    simp [r,force,weave,upper,h]
  have rx : r ∈ fits x := by
    intro d hd
    rw [eq _ (u _ hd),ite_eq_left (Finset.mem_image_of_mem _ hd),a _ hd]
  have rs : r ∈ fits (square n) := by
    intro d hd
    have top : 0 ≤ d.1.2 := by
      have e := ((sq_mem n d).mp hd).1
      simp [patch4] at e
      rcases e with e|e|e|e <;> rw [e] <;> simp
    rw [eq _ top]
    split
    · exact b _ hd
    · exact short_fits _ _ hd
  have sym : ∀ c, r (mirror c) = r c := by simp [r,upper_mirror]
  let s := x.image Prod.fst ∪ (Finset.range (2*n+1)).image (fun i : ℕ => ((i:ℤ), (0:ℤ)))
  have ext (c : Cell) (h : c ∉ (s ∪ s.image mirror).toList) : r c = .right := by
    have out : upper c ∉ s := by
      intro e
      apply h
      rw [Finset.mem_toList,Finset.mem_union]
      unfold upper at e
      split at e
      · exact .inl e
      · exact .inr (Finset.mem_image.mpr ⟨_,e,mirror_twice _⟩)
    rw [show r c = force x f (Home.plan n .right) (upper c) from rfl,force,weave,
      ite_eq_right (show upper c ∉ x.image Prod.fst from fun a => out (Finset.mem_union_left _ a))]
    change Home.plan n .right (upper c) = _
    unfold Home.plan
    split_ifs with i j
    · rfl
    · exfalso
      apply out
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(upper c).1.toNat,Finset.mem_range.mpr (by omega),Prod.ext (by simp;omega) j.1.symm⟩)
    · rfl
  obtain ⟨i,j,k⟩ := period_spec (contour_closes r _ _ ext home)
  refine ⟨r,rx,rs,⟨⟨i,j,k⟩,sym,by simp⟩,?_⟩
  intro c top ne
  have ex : c ∈ x.image Prod.fst := by
    by_contra miss
    exact ne ((eq c top).trans (ite_eq_right miss))
  obtain ⟨⟨c',s⟩,m,e⟩ := Finset.mem_image.mp ex
  change c' = c at e
  subst c'
  rw [show r c = s from rx _ m]
  exact m

theorem stepSet {S : Mask → Prop} (V : Both v)
    (cl : ∀ x y, S x → kernel v x y ≠ 0 → S y)
    {x : Mask} (sx : S x) {r : Tiles} (a : r ∈ fits x)
    {z} (w : Walk r home z) : S (x ∆ z) :=
  cl _ _ sx (possible V a (by rw [change];exact w))

theorem carry {x z d : Mask} {r : Tiles} (a : r ∈ fits x) (w : r ∈ fits z)
    (s : r ∈ fits d) : r ∈ fits ((x ∆ z) ∆ d) := by
  intro c h
  rcases Finset.mem_union.mp (Finset.symmDiff_subset_union h) with t|t
  · exact (Finset.mem_union.mp (Finset.symmDiff_subset_union t)).elim (a _) (w _)
  · exact s _ t

theorem writeNow (V : Both v) {S : Mask → Prop} (cl : ∀ x y, S x → kernel v x y ≠ 0 → S y)
    {n : ℕ} {x : Mask} (sx : S x) {r : Tiles} (a : r ∈ fits x) (b : r ∈ fits (square n))
    (h : Together (bend n r) r home (square n)) : S (x ∆ square n) := by
  obtain ⟨z,L,R⟩ := h
  have gate : r (tip n) = .right := b (tip n,.right) ((sq_mem n _).mpr ⟨by simp [tip,patch4],rfl⟩)
  have lift {m : Mask} (t : r ∈ fits m) (e : (tip n,Rotor.right) ∉ m) : bend n r ∈ fits m := by
    rintro ⟨c,s⟩ i
    have hh : r c = s := t _ i
    by_cases eq : c = tip n
    · subst c;rw [gate] at hh;subst s;exact (e i).elim
    · exact (ite_eq_right eq).trans hh
  have miss : (tip n,Rotor.right) ∉ z := by
    intro i
    have := L.agree _ i
    simp [bend] at this
  by_cases d : (tip n,Rotor.right) ∈ x
  · have w := stepSet V cl sx a R
    have m : r ∈ fits (x ∆ (z ∆ square n)) := matching
      (show r ∈ event x (x ∆ (z ∆ square n)) from ⟨a,by rw [change];exact R⟩)
    have t := stepSet V cl w (lift m (by
      have i : (tip n,Rotor.right) ∈ square n := (sq_mem n _).mpr ⟨by simp [tip,patch4],rfl⟩
      simp [Finset.mem_symmDiff,d,miss,i])) L
    have eq : (x ∆ (z ∆ square n)) ∆ z = x ∆ square n := by
      ext i; simp only [Finset.mem_symmDiff];tauto
    rwa [eq] at t
  · have w := stepSet V cl sx (lift a d) L
    have m : r ∈ fits (x ∆ z) := by
      intro c i
      rcases Finset.mem_union.mp (Finset.symmDiff_subset_union i) with j|j
      · exact a _ j
      by_cases u : c ∈ square n
      · exact b _ u
      · exact R.agree _ (Finset.mem_symmDiff.mpr (.inl ⟨j,u⟩))
    have t := stepSet V cl w m R
    rwa [symmDiff_assoc,change] at t

/-- Induction on the number of wrong locked turns relative to the fixed short road. -/
theorem switch (V : Both v) {S : Mask → Prop} (cl : ∀ x y, S x → kernel v x y ≠ 0 → S y)
    (n : ℕ) (x : Mask) (sx : S x) (k : ∃ l, Key x l) (ok : compatible x n) :
    S (x ∆ square n) := by
  generalize d : (bad n x).card = i
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    obtain ⟨l,K⟩ := k
    obtain ⟨r,a,b,C,f⟩ := prepare x n K.1 ok
    obtain ⟨z,w,_⟩ := arc_counts C.closed C.sym
    by_cases m : ∀ c : Cell, 0 ≤ c.2 → r c ≠ Home.plan n .right c → (c,r c) ∉ z
    · have h := solid K a w C (g := Home.plan n .right) (fun c h e => ⟨f c h e,m c h e⟩)
      exact writeNow V cl sx a b (turnAside n r b w proper_home (tip_used n h))
    push Not at m
    obtain ⟨c,hc,ne,hz⟩ := m
    have lt : bad n (x ∆ z) ⊂ bad n x := by
      constructor
      · intro p hp
        obtain ⟨j,u⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨?_,u⟩
        rcases Finset.mem_symmDiff.mp j with j|j
        · exact j.1
        have ee := w.agree p j.1
        have top := show Up (x ∆ z) from (update K
          (show r ∈ event x (x ∆ z) from ⟨a,by rw [change];exact w⟩) C).1
        rw [← ee] at u
        exact (show (p.1,r p.1) ∈ x from f p.1 (top _ (Finset.mem_symmDiff.mpr (.inr j))) u)
          |> fun t => by simpa [ee] using t
      · intro incl
        have j := f _ hc ne
        have h := incl (show (c,r c) ∈ bad n x from Finset.mem_filter.mpr ⟨j,ne⟩)
        simp [bad,Finset.mem_symmDiff,j,hz] at h
    have e : r ∈ event x (x ∆ z) := ⟨a,by rw [change];exact w⟩
    have t := ih _ ((Finset.card_lt_card lt).trans_eq d) _ (stepSet V cl sx a w)
      ⟨_,update K e C⟩ ⟨r,matching e,b⟩ rfl
    have p := stepSet V cl t (carry a w.agree b) w
    have eq : ((x ∆ z) ∆ square n) ∆ z = x ∆ square n := by
      ext i; simp only [Finset.mem_symmDiff];tauto
    rwa [eq] at p

theorem extinct (V : Both v) {a : Mask → ℝ≥0∞} (h : Stable v a) {x}
    (k : ∃ l, Key x l) (fit : (fits x).Nonempty) : a x = 0 := by
  obtain ⟨f,b⟩ := fit
  let c := a x / weight v x
  have wx := (weight_pos V b).ne'
  have sx : a x = c * weight v x := (ENNReal.div_mul_cancel wx (measure_ne_top _ _)).symm
  let S := fun y => weight v y ≠ 0 ∧ a y = c * weight v y
  have cl : ∀ x y, S x → kernel v x y ≠ 0 → S y := fun x y i e =>
    ⟨(odd_change i.1 e).1,equal_edge V h e i.1 i.2⟩
  obtain ⟨B,H⟩ := bounded_list (x.image Prod.fst).toList
  have far (i : ℕ) : compatible x (B+i) := by
    refine ⟨fun t => if t ∈ patch4 (B+i) then .right else f t,?_,?_⟩
    · intro d hd
      have j := (H d.1 (Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hd))).1
      have no : d.1 ∉ patch4 (B+i) := by
        intro g
        simp [patch4] at g
        rcases g with e|e|e|e <;> rw [e] at j <;> dsimp at j <;> omega
      simpa [no] using b _ hd
    · intro d hd
      obtain ⟨m,u⟩ := (sq_mem _ d).mp hd
      simp [m,u]
  let F := fun i => x ∆ square (B+i)
  have J : Function.Injective F := by
    intro i j e
    have eq : square (B+i) = square (B+j) := by
      simpa only [F,change] using congrArg (fun t => x ∆ t) e
    have u : (tip (B+i),Rotor.right) ∈ square (B+j) :=
      eq ▸ ((sq_mem _ _).mpr ⟨by simp [patch4,tip],rfl⟩ : (tip (B+i),Rotor.right) ∈ square (B+i))
    simp [sq_mem,tip,patch4] at u
    omega
  have bound (i : ℕ) : c * (low v)^(x.card+4) ≤ a (F i) := by
    have t := switch V cl (B+i) x ⟨wx,sx⟩ k (far i)
    rw [show a (F i) = c * weight v (F i) from t.2]
    obtain ⟨g,hg⟩ := nonempty_of_measure_ne_zero (show weight v (F i) ≠ 0 from t.1)
    refine mul_le_mul_right (weigh hg ?_) _
    refine (Finset.card_le_card Finset.symmDiff_subset_union).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    unfold square pins
    exact Finset.card_image_le.trans (by simp [patch4])
  have fin : (∑' _i : ℕ, c * low v ^ (x.card+4)) ≤ 1 :=
    (ENNReal.tsum_le_tsum bound).trans ((ENNReal.tsum_comp_le_tsum_of_injective J a).trans h.1)
  by_contra bad
  have cp : c ≠ 0 := by intro e; rw [e,zero_mul] at sx; contradiction
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero cp (pow_ne_zero _ (low_pos V).ne'))] at fin
  exact ENNReal.one_ne_top (top_unique fin)

end
end TurmiteLean.Redraw.Probability.Locks

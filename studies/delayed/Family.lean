import OrderAll
import TransferAll

/-!
# Literal delayed clocks, both orientations, all valid finite starts
No cyclic relabelling of the unpainted plane is used.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Delayed
open Memory Excursions Filter Asymptotics

/-- Maximum coordinate displacement from the initial site, including the terminal landing. -/
def radius (w : Word) (s : State) (T : ℕ) : ℕ :=
  (Finset.range (T+1)).sup fun t => WordAnt.distInf (pos w s t) s.cell

/-- Counts pre-turn times only. -/
def outside (w : Word) (s : State) (a T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => a ≤ WordAnt.distInf (pos w s t) s.cell).card

/-- Consequences on the unchanged physical walker. -/
structure Growth (w : Word) (s : State) : Prop where
  logarithmic : (fun T : ℕ => (radius w s T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T
  upper : ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → (radius w s T : ℝ) ≤ Real.log T / Real.log (50/49) + C
  tail : ∃ c K : ℕ, ∀ r T : ℕ, (outside w s (c+r) T : ℝ) ≤ (49/50)^r * T + K
  recurs : ∃ z : Cell, ∀ N, ∃ t ≥ N, pos w s t = z
  exclusion : ¬ Highway w s
  returns : DeepRead w s
  memory : ¬ BoundedMemory w s
  branches : Branches w s

theorem isometry (b : Bool) (a : ℤ) (p : Ant.P) (z : Cell) :
    WordAnt.distInf (front b a p) z = WordAnt.distInf p (back b a z) := by
  cases b <;> simp only [WordAnt.distInf, front, back, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem parity_choice (b : Bool) (s : State) : ∃ a : ℤ, Window.PoseOK (encode b a s) := by
  by_cases h : Window.PoseOK (encode b 0 s)
  · exact ⟨0,h⟩
  · refine ⟨1,?_⟩
    cases b <;> cases e : s.heading <;> simp [Window.PoseOK, encode, Ant.diag, back, e, compass, Ant.axis] at h ⊢ <;> omega

namespace Code
variable (x : Code) (b : Bool) {s : State}

/-- Finite paint implies finite nonzero visible stock. Some painted sites
may already have label zero, which only reduces that stock. -/
theorem ready (a : ℤ) (h : Window.PoseOK (encode b a s)) (p : Painted s) :
    @Window.Ready x.clock (encode b a s) := by
  refine ⟨h, ?_⟩
  obtain ⟨cs,hcs⟩ := p
  refine ((cs.finite_toSet).image (back b a)).subset ?_
  intro z hz
  refine ⟨front b a z, ?_, bf b a z⟩
  change front b a z ∈ cs
  by_contra bad
  exact hz (by change x.clock.label (s.symbols (front b a z)) = 0; rw [hcs _ bad, x.clock.start])

theorem trajectory (a : ℤ) (v : Valid (x.word b) s) (t : ℕ) :
    walk (x.word b) s t = x.decode b a (@Window.walk x.clock (encode b a s) t) := by
  induction t with
  | zero => exact (x.initial b a s v).symm
  | succ t ih => rw [walk, ih]; exact x.one_step b a _

theorem displacement (a : ℤ) (v : Valid (x.word b) s) (t : ℕ) :
    WordAnt.distInf (pos (x.word b) s t) s.cell =
      WordAnt.distInf (@Window.walk x.clock (encode b a s) t).p (encode b a s).p := by
  unfold pos
  rw [x.trajectory b a v]
  exact isometry _ _ _ _

theorem radius_eq (a : ℤ) (v : Valid (x.word b) s) :
    radius (x.word b) s = @Window.farthest x.clock (encode b a s) := by
  funext T
  unfold radius Window.farthest
  simp only [x.displacement b a v]

/-- This lower estimate does not require finite support. -/
theorem lower_bound (v : Valid (x.word b) s) (c : ℝ)
    (hc : c < 1 / (2 * Real.log (WordAnt.lam x.turns))) :
    ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ radius (x.word b) s T := by
  rw [x.radius_eq b 0 v]
  exact x.lower _ _ hc

theorem growth (v : Valid (x.word b) s) (p : Painted s) : Growth (x.word b) s := by
  let _ : Ant.Clock := x.clock
  obtain ⟨a, ha⟩ := parity_choice b s
  have r := x.ready b a ha p
  have ret : ∃ z, ∀ N, ∃ t ≥ N, pos (x.word b) s t = z := by
    obtain ⟨z,hz⟩ := Window.some_site_forever r
    refine ⟨front b a z, fun N => ?_⟩
    obtain ⟨t, ht, e⟩ := hz N
    exact ⟨t, ht, by simp only [pos, x.trajectory b a v, decode, e]⟩
  have nh := recurrent_exclusion ret
  have mix := x.both b
  have deep := deep_read mix v p nh
  refine ⟨?_, ?_, ?_, ret, nh, deep, mt (highway_iff_memory mix v p).mpr nh,
    (branches_iff_wide mix v p).mpr deep.wide⟩
  · rw [x.radius_eq b a v]; exact x.order _ r
  · rw [x.radius_eq b a v]; exact Window.upper r
  · unfold outside
    simp only [x.displacement b a v]
    exact Window.beyond_le r

end Code

/-- Arbitrary nonempty block list, arbitrary trailing padding, either chirality.
This hypothesis concerns the exact turn list starting at symbol zero. -/
theorem finite_start (b : Bool) (k : ℕ) (ks : List ℕ) (t : ℕ) (w : Word)
    (hw : w.turns = spelling b (k::ks) t) (s : State) (v : Valid w s) (p : Painted s) :
    Growth w s := by
  have e : w = (code k ks t).word b := by
    have ext {u v : Word} (H : u.turns = v.turns) : u = v := by
      cases u; cases v; simp_all
    exact ext (hw.trans (literal b k ks t).symm)
  subst w
  exact (code k ks t).growth b v p

theorem from_blank (b : Bool) (k : ℕ) (ks : List ℕ) (t : ℕ) :
    Growth ((code k ks t).word b) blank :=
  (code k ks t).growth b (valid_blank _) paint_blank

end TurmiteLean.Highways.Delayed

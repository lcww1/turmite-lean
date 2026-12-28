import MillerMirror

/-!
# LLRRL is the phase-one walk, reflected

Uses Josh Miller's RRRLL model and the prior LLLRR reflection. A positive
phase at infinitely many sites prevents use of the finite-start upper bound.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics
open Ant hiding norm step run face

def start : RRRLL.State := ⟨(0,0), .N, fun _ => 1⟩
def world : Ant.World := RRRLL.shifted 0 start

theorem infinite_background : ¬ RRRLL.FiniteStart start := by
  intro h
  have eq : {z | start.phase z ≠ 0} = Set.univ := by ext; simp [start]
  exact Set.infinite_univ (α := RRRLL.Site) (eq ▸ (show {z | start.phase z ≠ 0}.Finite from h))

def localColour (k : Fin 5) := (k.val+4)%5
def readBack (s : RRRLL.State) : State :=
  ⟨mirror s.site, face s.heading, fun z => localColour (s.phase (mirror z))⟩

theorem reflect_one (r : RRRLL.State) :
    step LLRRL (readBack r) = readBack (RRRLL.step r) := by
  have rot (k : Fin 5) (d : RRRLL.Dir) :
      Parity.turn (letter LLRRL (localColour k)) (face d) = face (RRRLL.turn k d) := by
    fin_cases k <;> cases d <;> rfl
  have inc (k : Fin 5) : (localColour k + 1) % LLRRL.turns.length = localColour (k+1) := by
    fin_cases k <;> rfl
  unfold letter at rot
  simp only [step, State.read, readBack, twice, RRRLL.step, rot, moves]
  congr 1
  funext z
  by_cases e : z = mirror r.site
  · subst z
    simp only [twice, ite_true, Function.update_self, inc]
  · have ne : mirror z ≠ r.site := fun h => e (by rw [← h, twice])
    simp only [ite_eq_right e, Function.update_of_ne ne]

theorem reflect_all (t : ℕ) : walk LLRRL blank t = readBack (RRRLL.run start t) := by
  induction t with
  | zero => simp [walk, RRRLL.run, start, readBack, face, mirror, blank, localColour]
  | succ t ih => rw [walk, RRRLL.run, ih, reflect_one]

abbrev R := radius LLRRL blank

theorem sameRadius : R = RRRLL.farthest start := by
  funext T
  unfold R MillerMirror.radius RRRLL.farthest
  congr 1
  funext t
  simp only [pos, reflect_all, readBack, mirror, RRRLL.dist]
  simp [blank,start]

theorem lower (c : ℝ) (hc : c < 1 / Real.log (28/3)) :
    ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ R T := by
  rw [sameRadius]
  exact RRRLL.lower start c hc

theorem pose : Window.PoseOK world := by unfold Window.PoseOK; decide +kernel

theorem off : Window.offFaces world ⊆ {(0,0)} := by
  rintro f ⟨_, neq⟩
  by_contra h
  apply neq
  have hf : Window.faceOf world ≠ f := fun e => h (show f = (0,0) from e.symm)
  rw [ite_eq_right hf]
  rfl

def outside (d : ℕ) : Set P := {f | d ≤ Ant.norm f}
noncomputable def H (d T : ℕ) := Window.windowTime (outside d) world T

theorem H_anti {a b : ℕ} (h : a ≤ b) (t : ℕ) : H b t ≤ H a t :=
  Window.windowTime_mono (fun _ e => le_trans h e) _ _

theorem H_le (d t : ℕ) : H d t ≤ t :=
  (Window.windowTime_mono (Set.subset_univ (outside d)) world t).trans_eq
    (Window.windowTime_univ world t)

/-- A large site distance forces visits to distant faces even if T is a landing. -/
theorem reach (d T : ℕ) : R T ≤ d+1 + H d T := by
  classical
  rw [sameRadius]
  refine (RRRLL.le_beyond start (d+1) T).trans (Nat.add_le_add_left ?_ _)
  unfold H Window.windowTime RRRLL.timeBeyond
  apply Finset.card_le_card
  intro t ht
  obtain ⟨lt, h⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨lt, ?_⟩
  have e : (Window.walk world t).p = ((RRRLL.run start t).site.1 + 0,
      (RRRLL.run start t).site.2) := ((RRRLL.rel_shifted 0 start).run t).site
  change d ≤ Ant.norm (Ant.nw (Window.walk world t).p (Window.walk world t).d)
  rw [e]
  change d+1 ≤ max ((RRRLL.run start t).site.1 - 0).natAbs
    ((RRRLL.run start t).site.2 - 0).natAbs at h
  cases (Window.walk world t).d <;> simp only [Ant.nw,Ant.norm] <;> omega

/-- The outer of the two incident face radii at a site. -/
def shell (z : P) := max (Ant.norm (ends z).1) (Ant.norm (ends z).2)
theorem touches (d : ℕ) (z : P) :
    Window.Touches (outside d) z ↔ d ≤ shell z := by
  simp [Window.Touches,outside,shell,le_max_iff]

def band (d T : ℕ) := (Window.sitesRead world T).filter fun p => d < shell p
def total (f : P → ℕ) (d T : ℕ) := ∑ z ∈ band d T, f z
def I (d T : ℕ) := total (Window.readsOf world T) d T
def C (d T : ℕ) := total (Window.turnsOf world T) d T

theorem I_le (d T : ℕ) : I d T ≤ H d T := by
  classical
  have eq : I d T = ((Finset.range T).filter fun t =>
      d < shell (Window.walk world t).p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (Window.walk world t).p)
      (t := band d T)]
    · unfold I total
      apply Finset.sum_congr rfl
      intro p hp
      have v := (Finset.mem_filter.mp hp).2
      unfold Window.readsOf
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro t _
      grind
    · intro t ht
      have ht := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2⟩
  rw [eq]
  unfold H Window.windowTime
  apply Finset.card_le_card
  apply Finset.monotone_filter_right
  intro t _ h
  apply Window.expand_far d
  have k := Window.ends_neighbour (Window.walk world t).p
  have a := (touches (d+1) _).mpr h
  rcases Window.face_ends (Window.pose_walk pose t) with e | e <;>
    rw [e] <;> rcases a with a | a
  · exact .inl a
  · exact .inr ⟨_, a, k.symm⟩
  · exact .inr ⟨_, a, k⟩
  · exact .inl a

/-- Miller's local theorem still applies since no site starts marked. -/
theorem local_time (d T : ℕ) : 20 * H (d+1) T ≤ 49 * C d T + 140 := by
  classical
  let S := outside (d+1)
  have dis : Disjoint S (Window.offFaces world) := by
    refine Set.disjoint_left.mpr ?_
    intro f hf h
    have e : f = (0,0) := off h
    change d+1 ≤ Ant.norm f at hf
    rw [e] at hf
    simp [Ant.norm] at hf
  have b := Window.local_window world T pose _ (Window.fine_of S pose dis)
  rw [← Window.time_card, Window.cost_card] at b
  have eq : C d T = ((Finset.range T).filter fun t =>
      Window.Touches S (Window.walk world t).p ∧ 3 ≤ Ant.phase (Window.walk world t)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (Window.walk world t).p)
      (t := band d T)]
    · unfold C total
      apply Finset.sum_congr rfl
      intro p hp
      have v : Window.Touches S p := (touches (d+1) p).mpr (Finset.mem_filter.mp hp).2
      unfold Window.turnsOf
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro t _
      grind
    · intro t ht
      have ht := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, (touches _ _).mp ht.2.1⟩
  rw [eq]
  exact b

end TurmiteLean.Highways.PhaseOne

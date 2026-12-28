import Results
import Growth

/-!
# LLLRR on the archived physical walker

The RRRLL theorems are from Josh Miller's Wander project, pinned by check.py.
This file proves the change of coordinates and the consequences for our
existing Memory and Excursions predicates. No change of phase or clock.
-/

set_option autoImplicit false

namespace TurmiteLean.Highways.MillerMirror
open Memory Short Excursions Filter Asymptotics

/-- Reflect east/west, then convert south-positive to north-positive. -/
def mirror (z : Cell) : Cell := (-z.1, -z.2)

@[simp] theorem twice (z : Cell) : mirror (mirror z) = z := by simp [mirror]

def face : RRRLL.Dir → Side
  | .N => .north | .E => .west | .S => .south | .W => .east

def unface : Side → RRRLL.Dir
  | .north => .N | .west => .E | .south => .S | .east => .W

def decode (r : RRRLL.State) : State :=
  ⟨mirror r.site, face r.heading, fun c => (r.phase (mirror c)).val⟩

def encode (s : State) (v : Valid LLLRR s) : RRRLL.State :=
  ⟨mirror s.cell, unface s.heading, fun c => ⟨s.symbols (mirror c), v (mirror c)⟩⟩

theorem round_trip (s : State) (v : Valid LLLRR s) : decode (encode s v) = s := by
  have inv : ∀ d, face (unface d) = d := by intro d; cases d <;> rfl
  simp [decode, encode, inv]

theorem finite_start {s : State} (v : Valid LLLRR s) (p : Painted s) :
    RRRLL.FiniteStart (encode s v) := by
  obtain ⟨cs, hp⟩ := p
  refine ((cs.finite_toSet).image mirror).subset ?_
  intro z hz
  refine ⟨mirror z, ?_, twice z⟩
  change mirror z ∈ cs
  by_contra h
  exact hz (Fin.ext (hp (mirror z) h))

theorem turns (k : Fin 5) (d : RRRLL.Dir) :
    Parity.turn (letter LLLRR k.val) (face d) = face (RRRLL.turn k d) := by
  fin_cases k <;> cases d <;> rfl

theorem moves (z : Cell) (d : RRRLL.Dir) :
    neighbour (mirror z) (face d) = mirror (RRRLL.ahead z d) := by
  cases d <;> apply Prod.ext <;> simp [neighbour, mirror, face, RRRLL.ahead] <;> omega

/-- Equality of the entire state, including cells away from the ant. -/
theorem one_move (r : RRRLL.State) : step LLLRR (decode r) = decode (RRRLL.step r) := by
  have h := turns (r.phase r.site) r.heading
  unfold letter at h
  simp only [step, State.read, decode, twice, RRRLL.step, h, moves]
  congr 1
  funext c
  by_cases e : c = mirror r.site
  · subst c
    simp only [twice, ite_true, Function.update_self]
    rfl
  · have ne : mirror c ≠ r.site := fun he => e (by rw [← he, twice])
    simp only [ite_eq_right e, Function.update_of_ne ne]

theorem all_times (s : State) (v : Valid LLLRR s) (t : ℕ) :
    walk LLLRR s t = decode (RRRLL.run (encode s v) t) := by
  induction t with
  | zero => exact (round_trip s v).symm
  | succ t ih => rw [walk, RRRLL.run, ih, one_move]

theorem sites (s : State) (v : Valid LLLRR s) (t : ℕ) :
    (RRRLL.run (encode s v) t).site = mirror (pos LLLRR s t) := by
  simp only [pos, all_times s v, decode, twice]

def radius (w : Word) (s : State) (T : ℕ) : ℕ :=
  (Finset.range (T+1)).sup fun t =>
    max ((pos w s t).1 - s.cell.1).natAbs ((pos w s t).2 - s.cell.2).natAbs

theorem radius_eq (s : State) (v : Valid LLLRR s) :
    radius LLLRR s = RRRLL.farthest (encode s v) := by
  funext T
  unfold radius RRRLL.farthest
  congr 1
  funext t
  rw [sites s v]
  have diff (a b : ℤ) : (-a - -b).natAbs = (a - b).natAbs := by
    rw [show -a - -b = -(a - b) by omega, Int.natAbs_neg]
  simp only [RRRLL.dist, encode, mirror, diff]

variable {s : State}

theorem logarithmic (v : Valid LLLRR s) (p : Painted s) :
    (fun T : ℕ => (radius LLLRR s T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T := by
  rw [radius_eq s v]
  exact RRRLL.order (finite_start v p)

theorem recurring_site (v : Valid LLLRR s) (p : Painted s) :
    ∃ c, ∀ N : ℕ, ∃ t ≥ N, pos LLLRR s t = c := by
  obtain ⟨z, hz⟩ := RRRLL.some_site_forever (finite_start v p)
  refine ⟨mirror z, fun N => ?_⟩
  obtain ⟨t, ht, eq⟩ := hz N
  exact ⟨t, ht, by rw [← eq, sites s v, twice]⟩

theorem no_highway (v : Valid LLLRR s) (p : Painted s) : ¬ Highway LLLRR s := by
  rintro ⟨N, P, d, _, ne, tr⟩
  have zero : mirror d = 0 := by
    apply RRRLL.no_highway (finite_start v p) N P
    intro t ht
    rw [sites s v, sites s v, tr t ht]
    apply Prod.ext <;> simp [mirror, shift] <;> omega
  exact ne (by rw [← twice d, zero]; rfl)

theorem consequences (v : Valid LLLRR s) (p : Painted s) :
    DeepRead LLLRR s ∧ Wide LLLRR s ∧ ¬ BoundedMemory LLLRR s ∧ Branches LLLRR s := by
  have mixed : Mixed LLLRR := by unfold Mixed; decide
  have nh := no_highway v p
  have deep := deep_read mixed v p nh
  exact ⟨deep, deep.wide, mt (highway_iff_memory mixed v p).mpr nh,
         (branches_iff_wide mixed v p).mpr deep.wide⟩

theorem blank_exclusion : ¬ Highway LLLRR blank := no_highway (valid_blank _) paint_blank

theorem blank_returns : DeepRead LLLRR blank :=
  (consequences (valid_blank _) paint_blank).1

/-- Literal powers keep the blank path. The colour alphabet may be larger. -/
theorem blank_power (k : ℕ) (hk : 0 < k) :
    ¬ Highway (power LLLRR k hk) blank ∧
    ((fun T : ℕ => (radius (power LLLRR k hk) blank T : ℝ)) =Θ[atTop]
      fun T : ℕ => Real.log T) := by
  refine ⟨mt (same_highway LLLRR k hk).mp blank_exclusion, ?_⟩
  unfold radius
  rw [same_path]
  exact logarithmic (valid_blank _) paint_blank

theorem double_exclusion :
    ¬ Highway ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ blank :=
  (blank_power 2 (by decide)).1

theorem triple_exclusion :
    ¬ Highway ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,
                .left,.left,.left,.right,.right], by decide⟩ blank :=
  (blank_power 3 (by decide)).1

#print axioms round_trip
#print axioms finite_start
#print axioms one_move
#print axioms all_times
#print axioms radius_eq
#print axioms logarithmic
#print axioms recurring_site
#print axioms no_highway
#print axioms consequences
#print axioms blank_exclusion
#print axioms blank_returns
#print axioms blank_power
#print axioms double_exclusion
#print axioms triple_exclusion

end TurmiteLean.Highways.MillerMirror

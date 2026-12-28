import Velocity.Scales

/-! Running Chebyshev displacement, including the last landing.
Everything up to and including the highway error estimate is discrete. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory Finset

def offset (w : Word) (s : State) (t : ℕ) : Cell := delta s.cell (pos w s t)

def size (v : Cell) := max v.1.natAbs v.2.natAbs

def radius (w : Word) (s : State) (T : ℕ) :=
  (range (T+1)).sup fun t => size (offset w s t)

theorem at_most (w : Word) (s : State) {t T : ℕ} (h : t ≤ T) :
    size (offset w s t) ≤ radius w s T :=
  le_sup (f:=fun u => size (offset w s u)) (mem_range.mpr (by omega : t < T+1))

variable {w : Word} {s : State}

theorem clear_start (w : Word) (paint : Painted s) (e : Side) :
    ∃ B : ℤ, height w s e 0 < B ∧ Clear s e B := by
  obtain ⟨cs,hcs⟩ := paint
  let f (z : Cell) := (coord e z).toNat
  let m := (s.cell :: cs).toFinset.sup f
  have bound (z : Cell) (hz : z ∈ s.cell :: cs) : coord e z ≤ (m:ℤ) := by
    have u : f z ≤ m := le_sup (f:=f) (List.mem_toFinset.mpr hz)
    unfold f at u; omega
  refine ⟨(m:ℤ)+1,?_,?_⟩
  · change coord e s.cell < _
    have := bound s.cell (by simp)
    omega
  · intro z hz
    apply hcs
    intro mem
    have := bound z (by simp [mem])
    omega

theorem slow_radius (valid : Valid w s) (paint : Painted s)
    (no : ¬ ∃ e, Tail w s e) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ T, radius w s T ≤ C + T/k := by
  have axis (e : Side) : ∃ C : ℕ, ∀ t,
      coord e (pos w s t) - coord e s.cell ≤ (C + t/k : ℕ) := by
    obtain ⟨B,start,clean⟩ := clear_start w paint e
    exact slow_axis valid clean start (fun h => no ⟨e,h⟩) k hk
  obtain ⟨a,east⟩ := axis .east
  obtain ⟨b,west⟩ := axis .west
  obtain ⟨c,north⟩ := axis .north
  obtain ⟨d,south⟩ := axis .south
  refine ⟨a+b+c+d,fun T => Finset.sup_le fun t ht => ?_⟩
  have le : t/k ≤ T/k := Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp ht))
  have l := east t
  have r := west t
  have u := north t
  have v := south t
  simp only [coord] at l r u v
  simp only [size,offset,delta]
  generalize t/k = n at *
  generalize T/k = m at *
  omega

/-- A translating tail has bounded error about a straight line even
when the initial segment is included. The error is scaled by p. -/
theorem periodic_error {f : ℕ → ℤ} {A p : ℕ} {d : ℤ} (hp : 0 < p)
    (tail : ∀ t, A ≤ t → f (t+p) = f t + d) :
    ∃ C : ℕ, ∀ t : ℕ, ((p:ℤ)*f t - t*d).natAbs ≤ C := by
  let error (t : ℕ) := ((p:ℤ)*f t - t*d).natAbs
  refine ⟨(range (A+p)).sup error,fun t => ?_⟩
  change error t ≤ _
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t < A+p
    · exact le_sup (f:=error) (mem_range.mpr early)
    have same (u : ℕ) (hu : A ≤ u) : error (u+p) = error u := by
      unfold error
      rw [tail u hu,Nat.cast_add]
      congr 1
      ring
    have prev := same (t-p) (by omega)
    rw [Nat.sub_add_cancel (by omega : p ≤ t)] at prev
    exact prev.le.trans (ih (t-p) (by omega))

def Error (f : ℕ → ℤ) (p : ℕ) (d : ℤ) (C : ℕ) :=
  ∀ t : ℕ, ((p:ℤ)*f t - t*d).natAbs ≤ C

theorem components {A p : ℕ} {v : Cell} (hp : 0 < p) (tr : Translates w s A p v) :
    ∃ C : ℕ, Error (fun t => (offset w s t).1) p v.1 C ∧
             Error (fun t => (offset w s t).2) p v.2 C := by
  obtain ⟨a,ha⟩ := periodic_error (f:=fun t => (offset w s t).1) (d:=v.1) (A:=A) hp
    (fun t ht => by simp only [offset,delta,tr t ht,shift];omega)
  obtain ⟨b,hb⟩ := periodic_error (f:=fun t => (offset w s t).2) (d:=v.2) (A:=A) hp
    (fun t ht => by simp only [offset,delta,tr t ht,shift];omega)
  exact ⟨max a b,fun t => (ha t).trans (le_max_left _ _),
    fun t => (hb t).trans (le_max_right _ _)⟩

theorem coordinate_error {f : ℕ → ℤ} {p C : ℕ} {d : ℤ}
    (h : Error f p d C) (t : ℕ) :
    p*(f t).natAbs ≤ t*d.natAbs + C ∧ t*d.natAbs ≤ p*(f t).natAbs + C := by
  have eq (a b : ℤ) (e : (a-b).natAbs ≤ C) :
      a.natAbs ≤ b.natAbs+C ∧ b.natAbs ≤ a.natAbs+C := by omega
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using eq _ _ (h t)

theorem radius_error {w : Word} {s : State} {v : Cell} {p C : ℕ}
    (x : Error (fun t => (offset w s t).1) p v.1 C)
    (y : Error (fun t => (offset w s t).2) p v.2 C) :
    Error (fun T => radius w s T) p (size v) C := by
  have point (t : ℕ) :
      p*size (offset w s t) ≤ t*size v + C ∧ t*size v ≤ p*size (offset w s t) + C := by
    have := coordinate_error x t
    have := coordinate_error y t
    have mm (k a b : ℕ) : k*max a b = max (k*a) (k*b) := by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left k h)]
      · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left k h)]
    simp only [size,mm]
    omega
  intro T
  have upper : p*radius w s T ≤ T*size v + C := by
    obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup (range (T+1))
      (nonempty_range_iff.mpr (by omega)) (fun u => size (offset w s u))
    have le : t ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [radius,eq]
    exact (point t).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  have lower := (point T).2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left p (at_most w s (le_refl T))) C)
  rw [← Nat.cast_mul,← Nat.cast_mul]
  omega

end TurmiteLean.Highways.Velocity

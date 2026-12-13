import TurmiteLean.Parity.PeakPending

/-! Greedy matching between successive lap drifts. The inputs to the
scan are heights, including the opening score zero. A positive change
uses retained inward units first. A negative change restores them up
to capacity. The smallest capacity giving the exact high point depends
on the order of falls before a maximum and rises after it. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias

structure Account where
  unpaid : Nat
  lost : Nat
  deriving DecidableEq, Repr

def Account.reserve (x : Account) (z : Int) := (x.unpaid : Int) - x.lost - z

def Account.read (x : Account) (c : Nat) (y : Int) : Account :=
  ⟨max x.unpaid (y + x.lost).toNat, max x.lost ((x.unpaid : Int) - y - c).toNat⟩

theorem Account.step (x : Account) (c : Nat) (z y : Int) :
    let r := x.reserve z - (y-z)
    let next := x.read c y
    next.unpaid = x.unpaid + (-r).toNat ∧
    next.lost = x.lost + (r-c).toNat ∧
    next.reserve y = max 0 (min (c : Int) r) := by
  simp only [reserve,read]
  omega

def run (c : Nat) (x : Account) : List Int → Account
  | [] => x
  | y::ys => run c (x.read c y) ys

def empty : Account := ⟨0,0⟩

def unpaid (c : Nat) (xs : List Int) := (run c empty xs).unpaid

theorem append (c : Nat) (x : Account) (p q : List Int) :
    run c x (p++q) = run c (run c x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append,run,ih]

theorem increasing (c : Nat) (x : Account) (xs : List Int) :
    x.unpaid ≤ (run c x xs).unpaid ∧ x.lost ≤ (run c x xs).lost := by
  induction xs generalizing x with
  | nil => simp [run]
  | cons z zs ih =>
    rw [run]
    have h := ih (x.read c z)
    simp only [Account.read] at *
    omega

theorem compare (c d : Nat) (cap : c ≤ d) (x y : Account)
    (u : y.unpaid ≤ x.unpaid) (l : y.lost ≤ x.lost) (xs : List Int) :
    (run d y xs).unpaid ≤ (run c x xs).unpaid ∧
    (run d y xs).lost ≤ (run c x xs).lost := by
  induction xs generalizing x y with
  | nil => exact ⟨u,l⟩
  | cons z zs ih =>
    rw [run,run]
    apply ih <;> simp only [Account.read] <;> omega

theorem antitone {c d : Nat} (cap : c ≤ d) (xs : List Int) :
    unpaid d xs ≤ unpaid c xs :=
  (compare c d cap empty empty (Nat.le_refl _) (Nat.le_refl _) xs).1

theorem dominates (c : Nat) (x : Account) (xs : List Int) (z : Int) (mem : z ∈ xs) :
    z ≤ ((run c x xs).unpaid : Int) := by
  induction xs generalizing x with
  | nil => simp at mem
  | cons y ys ih =>
    rw [run]
    rcases List.mem_cons.mp mem with rfl|later
    · have up := (increasing c (x.read c z) ys).1
      simp only [Account.read] at *
      omega
    · exact ih _ later

/-- A fall or rise compares arbitrary ordered boundary clocks, not
necessarily adjacent ones. -/
def Drops (c : Nat) (xs : List Int) := xs.Pairwise (fun (a b : Int) => a-b ≤ c)
def Climbs (c : Nat) (xs : List Int) := xs.Pairwise (fun (a b : Int) => b-a ≤ c)

private theorem no_loss (c : Nat) (x : Account) (xs : List Int) (zero : x.lost = 0) :
    (run c x xs).lost = 0 ↔ Drops c ((x.unpaid : Int)::xs) := by
  induction xs generalizing x with
  | nil => simp [run,Drops,zero]
  | cons z zs ih =>
    rw [run]
    by_cases ok : (x.unpaid : Int)-z ≤ c
    · have keep : (x.read c z).lost = 0 := by simp only [Account.read]; omega
      rw [ih _ keep]
      simp only [Drops,List.pairwise_cons,Account.read,List.mem_cons]
      constructor
      · rintro ⟨h,ord⟩
        refine ⟨?_,?_,ord⟩
        · intro a m
          rcases m with rfl|m
          · exact ok
          · have := h a m; omega
        · intro a m; have := h a m; omega
      · rintro ⟨h,k,ord⟩
        refine ⟨?_,ord⟩
        intro a m
        have := h a (Or.inr m)
        have := k a m
        omega
    · have up := (increasing c (x.read c z) zs).2
      simp only [Account.read] at up ⊢
      have gt : (run c (x.read c z) zs).lost ≠ 0 := by
        simp only [Account.read]; omega
      exact iff_of_false gt (fun h => ok ((List.pairwise_cons.mp h).1 z (by simp)))


/-- When no more unpaid gain is allowed, the lower reference level
is the running minimum, initially unpaid minus capacity and loss. -/
private theorem no_gain (c : Nat) (x : Account) (xs : List Int) :
    (run c x xs).unpaid = x.unpaid ↔
      Climbs c (((x.unpaid : Int)-c-x.lost)::xs) := by
  induction xs generalizing x with
  | nil => simp [run,Climbs]
  | cons z zs ih =>
    rw [run]
    by_cases ok : z+x.lost ≤ (x.unpaid : Int)
    · have keep : (x.read c z).unpaid = x.unpaid := by simp only [Account.read]; omega
      have eq := ih (x.read c z)
      rw [keep] at eq
      rw [eq]
      simp only [Climbs,List.pairwise_cons,Account.read,List.mem_cons]
      constructor
      · rintro ⟨h,ord⟩
        refine ⟨?_,?_,ord⟩
        · intro a m
          rcases m with rfl|m
          · omega
          · have := h a m; omega
        · intro a m; have := h a m; omega
      · rintro ⟨h,k,ord⟩
        refine ⟨?_,ord⟩
        intro a m
        have := h a (Or.inr m)
        have := k a m
        omega
    · have up := (increasing c (x.read c z) zs).1
      have gt : (run c (x.read c z) zs).unpaid ≠ x.unpaid := by
        simp only [Account.read] at up ⊢; omega
      apply iff_of_false gt
      intro h
      have := (List.pairwise_cons.mp h).1 z (by simp)
      omega

private theorem bounded_before (c : Nat) (x : Account) (p : List Int) (h : Nat)
    (bounded : ∀ z ∈ p, z ≤ (h : Int)) (initial : x.unpaid ≤ h)
    (ok : (run c x p).lost = 0) : (run c x p).unpaid ≤ h := by
  induction p generalizing x with
  | nil => exact initial
  | cons z zs ih =>
    have prev := (increasing c x (z::zs)).2
    have val := bounded z (by simp)
    rw [run] at ok ⊢
    exact ih _ (fun a m => bounded a (List.mem_cons_of_mem _ m))
      (by rw [← run] at ok; simp only [Account.read]; omega) ok

/-- To recover the exact peak h it is necessary and sufficient to
retain every fall before this peak and cover every rise afterwards.
The peak may be any occurrence of the maximum, including a tie. -/
theorem exact_iff (c h : Nat) (p q : List Int)
    (pre : ∀ z ∈ p, z ≤ (h : Int)) (post : ∀ z ∈ q, z ≤ (h : Int)) :
    unpaid c (p ++ (h : Int)::q) = h ↔ Drops c (0::p) ∧ Climbs c q := by
  let y := run c empty p
  have suff : y.lost = 0 ↔ Drops c (0::p) := no_loss c empty p rfl
  have apex (zero : y.lost = 0) : y.read c h = ⟨h,0⟩ := by
    have le : y.unpaid ≤ h := bounded_before c empty p h pre (Nat.zero_le _) zero
    unfold Account.read
    congr 1 <;> omega
  have later : (run c ⟨h,0⟩ q).unpaid = h ↔ Climbs c q := by
    have cond := no_gain c ⟨h,0⟩ q
    simp only [Climbs,List.pairwise_cons] at cond ⊢
    rw [cond]
    exact ⟨fun v => v.2,fun v => ⟨fun z hz => by have := post z hz; omega,v⟩⟩
  rw [unpaid,append,run]
  change (run c (y.read c h) q).unpaid = h ↔ _
  constructor
  · intro same
    have bound := (increasing c (y.read c h) q).1
    have zero : y.lost = 0 := by simp only [Account.read] at same bound; omega
    rw [apex zero] at same
    exact ⟨suff.mp zero,later.mp same⟩
  · rintro ⟨drops,climbs⟩
    rw [apex (suff.mpr drops)]
    exact later.mpr climbs


def largest : List Nat → Nat
  | [] => 0
  | x::xs => max x (largest xs)

private theorem largest_le (f : Int → Nat) (xs : List Int) (c : Nat) :
    largest (xs.map f) ≤ c ↔ ∀ a ∈ xs, f a ≤ c := by
  induction xs with
  | nil => simp [largest]
  | cons x xs ih =>
    simp only [List.map_cons,largest,List.forall_mem_cons,Nat.max_le,ih]

/-- Largest positive directed difference over all ordered pairs. -/
def swing (diff : Int → Int → Int) : List Int → Nat
  | [] => 0
  | x::xs => max (largest (xs.map fun y => (diff x y).toNat)) (swing diff xs)

private theorem swing_le (diff : Int → Int → Int) (xs : List Int) (c : Nat) :
    swing diff xs ≤ c ↔ xs.Pairwise (fun x y => diff x y ≤ (c : Int)) := by
  induction xs with
  | nil => simp [swing]
  | cons x xs ih =>
    rw [swing,Nat.max_le,List.pairwise_cons,largest_le,ih]
    simp

def needed (p q : List Int) :=
  max (swing (fun a b => a-b) (0::p)) (swing (fun a b => b-a) q)

theorem capacity_threshold (c h : Nat) (p q : List Int)
    (pre : ∀ z ∈ p, z ≤ (h : Int)) (post : ∀ z ∈ q, z ≤ (h : Int)) :
    unpaid c (p ++ (h : Int)::q) = h ↔ needed p q ≤ c := by
  rw [exact_iff c h p q pre post,needed,Nat.max_le,swing_le,swing_le]
  rfl

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias

import TurmiteLean.Parity.PendingRelease

/-! Measure a pause from the origin, using the same outward
orientations as the score. Reaching a line and crossing beyond
it are different thresholds for an integer walk. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

open Excursion

def height (k : LineKey) (c : Cell) : Int :=
  -orient k (match k.1 with | .horizontal => c.1 | .vertical => c.2)

def level (k : LineKey) := -orient k k.2

theorem origin (k : LineKey) (away : k ≠ (.vertical,-1)) :
    height k (0,0) = 0 ∧ level k = (k.2.natAbs : Int) := by
  obtain ⟨u,z⟩ := k
  cases u <;> simp [height,level,orient,toward] at * <;> split <;> omega

/-- Include both endpoints. -/
def depth (σ : SymbolField) (k : LineKey) (a : Nat) : Nat → Int
  | 0 => height k (W σ a).cell
  | n+1 => max (height k (W σ a).cell) (depth σ k (a+1) n)

private theorem step_geometry (k : LineKey) (c : Cell) (d : Side) :
    let x := height k c
    let y := height k (neighbour c d)
    (axisKey (c,d) = k ↔ x = level k ∧ y ≠ x) ∧
    (launch k (c,d) = true ↔ x ≤ level k ∧ level k < y) := by
  cases h : toward k <;> obtain ⟨u,z⟩ := k <;> cases u <;> cases d <;>
    simp [height,level,orient,launch,axisKey,neighbour,directionSign,h] <;> omega

theorem depth_start (σ : SymbolField) (k : LineKey) (a n : Nat) :
    height k (W σ a).cell ≤ depth σ k a n := by
  cases n <;> simp [depth] <;> omega

theorem crosses (σ : SymbolField) (k : LineKey) (a n : Nat)
    (inside : height k (W σ a).cell ≤ level k) :
    level k < depth σ k a n ↔ ∃ e ∈ trace σ a n, launch k e = true := by
  induction n generalizing a with
  | zero => simp [depth,trace]; omega
  | succ n ih =>
    have step : launch k ((W σ a).cell,exitSide (W σ a)) = true ↔
        height k (W σ a).cell ≤ level k ∧ level k < height k (W σ (a+1)).cell :=
      (step_geometry k _ _).2
    rw [depth,trace]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,step]
    by_cases h : height k (W σ (a+1)).cell ≤ level k
    · rw [← ih (a+1) h]
      omega
    · have := depth_start σ k (a+1) n
      omega

private theorem contact_inside (σ : SymbolField) (k : LineKey) (a n : Nat)
    (finish : height k (W σ (a+n)).cell < level k) :
    level k ≤ depth σ k a n ↔ ∃ e ∈ trace σ a n, axisKey e = k := by
  induction n generalizing a with
  | zero => simp [depth,trace] at *; omega
  | succ n ih =>
    have h := ih (a+1) (by rwa [show a+1+n = a+(n+1) by omega])
    have step : axisKey ((W σ a).cell,exitSide (W σ a)) = k ↔
        height k (W σ a).cell = level k ∧
        height k (W σ (a+1)).cell ≠ height k (W σ a).cell := (step_geometry k _ _).1
    have jump (x : Cell) (d : Side) : height k x ≤ height k (neighbour x d) + 1 := by
      cases pol : toward k <;> cases u : k.1 <;> cases d <;>
        simp [height,orient,pol,u,neighbour] <;> omega
    have one : height k (W σ a).cell ≤ height k (W σ (a+1)).cell + 1 :=
      jump _ (exitSide (W σ a))
    have rest := depth_start σ k (a+1) n
    rw [depth,trace]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,step,← h]
    omega

private theorem central (σ : SymbolField) (a n : Nat) (start : AtOrigin (W σ a))
    (two : 2 ≤ n) (u : Axis) : ∃ e ∈ trace σ a n, axisKey e = (u,0) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le two
  rw [show 2+l = (l+1)+1 by omega,trace,trace]
  have hand : exitSide (W σ a) = .west ∨ exitSide (W σ a) = .east := by
    unfold exitSide
    rw [start.2]
    cases rotorOf ((W σ a).symbols (W σ a).cell) <;> decide
  cases u with
  | horizontal =>
    refine ⟨_,List.mem_cons_self,?_⟩
    rcases hand with h|h <;> rw [start.1,h] <;> rfl
  | vertical =>
    refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    have loc : (W σ (a+1)).cell = neighbour (W σ a).cell (exitSide (W σ a)) := rfl
    have dir : (W σ (a+1)).heading = exitSide (W σ a) := rfl
    cases pol : rotorOf ((W σ (a+1)).symbols (W σ (a+1)).cell) <;>
      rcases hand with h|h <;> unfold exitSide <;> rw [pol,loc,dir,h,start.1] <;> rfl

/-- For a nonempty pause made of complete laps the two tests differ
by precisely one lattice spacing. This includes the central lines. -/
theorem reach (σ : SymbolField) (k : LineKey) (a n : Nat)
    (away : k ≠ (.vertical,-1)) (start : AtOrigin (W σ a))
    (stop : AtOrigin (W σ (a+n))) (two : 2 ≤ n) :
    let r := (k.2.natAbs : Int)
    let t := trace σ a n
    (r ≤ depth σ k a n ↔ ∃ e ∈ t, axisKey e = k) ∧
    (r < depth σ k a n ↔ ∃ e ∈ t, launch k e = true) := by
  intro r t
  obtain ⟨zero,lev⟩ := origin k away
  have le : height k (W σ a).cell ≤ level k := by rw [start.1,zero,lev]; omega
  unfold r t
  rw [← lev]
  refine ⟨?_,crosses σ k a n le⟩
  by_cases z : k.2 = 0
  · have h : level k = 0 := by rw [lev,z]; rfl
    have l := depth_start σ k a n
    rw [start.1,zero] at l
    have eq : (k.1,0) = k := by rw [← z]
    exact ⟨fun _ => eq ▸ central σ a n start two k.1,fun _ => h.symm ▸ l⟩
  exact contact_inside σ k a n (by rw [stop.1,zero,lev]; omega)

private theorem last_mem (v : Int) (xs ys : List Side) (hit : ys ≠ [])
    (p : leftover (xs++ys) = some v) : v ∈ ys.map directionSign := by
  match xs with
  | [] =>
    match ys with
    | [] => contradiction
    | [d] => simpa [leftover,eq_comm] using p
    | d::e::ys =>
      simp only [List.nil_append,leftover] at p
      cases ys with
      | nil => simp [leftover] at p
      | cons u us =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (last_mem v [] (u::us) (by simp) (by simpa using p)))
  | [d] =>
    cases ys with
    | nil => contradiction
    | cons e ys =>
      simp only [List.cons_append,List.nil_append,leftover] at p
      cases ys with
      | nil => simp [leftover] at p
      | cons u us =>
        exact List.mem_cons_of_mem _ (last_mem v [] (u::us) (by simp) (by simpa using p))
  | d::e::xs =>
    simp only [List.cons_append,leftover] at p
    exact last_mem v xs ys hit p
termination_by xs.length + ys.length

private theorem pending_tail (v : Int) (s : Symbol) (xs ys : List Side) (hit : ys ≠ [])
    (p : pending s (xs++ys) = some v) : v ∈ ys.map directionSign := by
  unfold pending at p
  split at p
  · exact last_mem v xs ys hit p
  · cases xs with
    | cons d ds => exact last_mem v ds ys hit p
    | nil =>
      cases ys with
      | nil => contradiction
      | cons e ys =>
        cases ys with
        | nil => simp [leftover] at p
        | cons u us =>
          exact List.mem_cons_of_mem _ (last_mem v [] (u::us) (by simp) (by simpa using p))

/-- Even when the pause reaches the line, it cannot create a new
outward supplier unless it goes strictly beyond the line. -/
theorem no_opening (σ : SymbolField) (a n : Nat) (start : SymbolField) (S : List Cell)
    (k : LineKey) (p t : List Event) (home : AtOrigin (W σ a)) (away : k ≠ (.vertical,-1))
    (shallow : depth σ k a n ≤ (k.2.natAbs : Int)) :
    opened start S k p (trace σ a n) t = 0 := by
  obtain ⟨zero,lev⟩ := origin k away
  have le : height k (W σ a).cell ≤ level k := by rw [home.1,zero,lev]; omega
  have no : ¬∃ e ∈ trace σ a n, launch k e = true :=
    mt (crosses σ k a n le).mpr (by omega)
  unfold opened
  have one (c : Cell) (key : siteLine c = k) (hit : exits c (trace σ a n) ≠ []) :
      matchAt start k (p++trace σ a n) t c = 0 := by
    unfold matchAt meets
    split
    · rename_i eq
      have h := eq.1
      rw [show exits c (p++trace σ a n) = exits c p ++ exits c (trace σ a n)
        by simp [exits]] at h
      obtain ⟨d,mem,sign⟩ := List.mem_map.mp (pending_tail _ _ _ _ hit h)
      obtain ⟨⟨u,v⟩,inside,eq⟩ := List.mem_filterMap.mp mem
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      have line : axisKey (u,v) = k := (physical_key σ a n _ inside).symm.trans key
      exact False.elim (no ⟨(u,v),inside,by
        cases pol : toward k <;> simp [launch,line,orient,sign,outsideSign,pol]⟩)
    · rfl
  induction S with
  | nil => rfl
  | cons c cs ih =>
    by_cases key : siteLine c = k
    · by_cases hit : exits c (trace σ a n) = []
      · simp [key,hit,ih]
      · simp [key,hit,one c key hit,ih]
    · simp [key,ih]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

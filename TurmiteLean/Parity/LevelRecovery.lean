import TurmiteLean.Parity.ZeroDeficit

/-! A sharp test for a spurious zero. Histories here are in reverse
time order. Scan back while the net rise is nonnegative. A cap at most
the largest such rise can make a positive deficit look like zero. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level

def debt (b : Nat) : List Contest → Nat
  | [] => b
  | x::xs => debt b xs + x.back - x.out

def stored (b c : Nat) : List Contest → Nat
  | [] => b
  | x::xs => step c (stored b c xs) x

/-- One more than the largest admissible reverse running sum, starting
at t. The opening boundary is excluded since the initial debt is exact.
A negative running sum ends the search for a possible reset. -/
def limit (t : Nat) : List Contest → Nat
  | [] => 0
  | x::xs =>
    if t+x.out < x.back then t+1
    else max (t+1) (limit (t+x.out-x.back) xs)

theorem stored_le (b c t : Nat) (hist : List Contest) :
    stored b c hist ≤ t ↔ debt b hist ≤ t ∨ c < limit t hist := by
  induction hist generalizing t with
  | nil => simp [stored,debt,limit]
  | cons x xs ih =>
    simp only [stored,debt,step,limit]
    split
    · omega
    · have := ih (t+x.out-x.back)
      omega

/-- The first cap that blocks a false charge at this boundary.
A genuine zero or a nonpositive next drift needs no test. -/
def required (b : Nat) (hist : List Contest) (x : Contest) :=
  if debt b hist = 0 ∨ rise x = 0 then 0 else limit 0 hist

theorem one_charge (b c : Nat) (hist : List Contest) (x : Contest)
    (h : x.deficit = debt b hist) :
    (if stored b c hist = 0 then rise x else 0) =
      charge x + if c < required b hist x then rise x else 0 := by
  have := stored_le b c 0 hist
  unfold required charge
  split <;> split <;> split <;> split <;> omega

def overcount (b c : Nat) (hist : List Contest) : List Contest → Nat
  | [] => 0
  | x::xs => (if c < required b hist x then rise x else 0) + overcount b c (x::hist) xs

def least (b : Nat) (hist : List Contest) : List Contest → Nat
  | [] => 0
  | x::xs => max (required b hist x) (least b (x::hist) xs)

theorem accounting (b c : Nat) (hist xs : List Contest) (h : linked (debt b hist) xs) :
    capped c (stored b c hist) xs = onLevel (records xs) + overcount b c hist xs := by
  rw [sum_charge]
  induction xs generalizing hist with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,tail⟩ := h
    have next : debt b (x::hist) = x.next := by rw [debt,Contest.next,hx,Nat.add_comm]
    have rest := ih (x::hist) (next.symm ▸ tail)
    rw [stored] at rest
    rw [capped,rest,one_charge b c hist x hx,overcount,List.map_cons,List.sum_cons]
    omega

theorem exact_threshold (b c : Nat) (xs : List Contest) (h : linked b xs) :
    capped c b xs = onLevel (records xs) ↔ least b [] xs ≤ c := by
  have criterion (hist ys : List Contest) :
      overcount b c hist ys = 0 ↔ least b hist ys ≤ c := by
    induction ys generalizing hist with
    | nil => simp [overcount,least]
    | cons x ys ih =>
      have tail := ih (x::hist)
      rw [overcount,least]
      by_cases zero : rise x = 0
      · simp [required,zero,tail]
      · split <;> omega
  have eq : capped c b xs = onLevel (records xs) + overcount b c [] xs :=
    accounting b c [] xs h
  rw [eq, Nat.add_eq_left, criterion]

private theorem dip (b c t : Nat) (hist : List Contest)
    (shortfall : t < debt b hist) (small : c < limit t hist) :
    ∃ recent older, hist = recent ++ older ∧ older ≠ [] ∧
      c + inwardTotal recent ≤ t + outwardTotal recent ∧
      t + outwardTotal recent < debt b older + inwardTotal recent := by
  induction hist generalizing t with
  | nil => simp [limit] at small
  | cons x xs ih =>
    by_cases h : c ≤ t
    · exact ⟨[],x::xs,rfl,by simp,by simpa [inwardTotal,outwardTotal] using h,
        by simpa [inwardTotal,outwardTotal] using shortfall⟩
    rw [limit] at small
    rw [debt] at shortfall
    split at small
    · omega
    · obtain ⟨u,v,eq,ne,a,d⟩ := ih (t+x.out-x.back) (by omega) (by omega)
      refine ⟨x::u,v,by simp [eq],ne,?_⟩
      simp only [inwardTotal,outwardTotal,List.map_cons,List.sum_cons] at a d ⊢
      omega

/-- A false charge requires a positive deficit strictly larger than
the cap, followed by a recovery of at least the cap that still falls
short. Including the next piece gives strictly more than the cap.
The nonempty older part places the dip after the gap opening. -/
theorem false_requires_recovery (b c : Nat) (hist : List Contest) (x : Contest)
    (falseHit : c < required b hist x) :
    ∃ recent older, hist = recent ++ older ∧ older ≠ [] ∧
      c + inwardTotal recent ≤ outwardTotal recent ∧
      outwardTotal recent < debt b older + inwardTotal recent ∧
      c + inwardTotal recent + x.back < outwardTotal recent + x.out := by
  unfold required at falseHit
  split at falseHit
  · omega
  · rename_i h
    obtain ⟨u,v,eq,ne,a,d⟩ := dip b c 0 hist (by omega) falseHit
    refine ⟨u,v,eq,ne,?_⟩
    unfold rise at h
    omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level

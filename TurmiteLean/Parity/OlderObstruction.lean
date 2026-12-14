import TurmiteLean.Parity.OlderSpacing

/-! A local obstruction to a spatial bound from contact timing alone.
These are projections onto one line, with no assertion that they come
from a connected lap or the blank orbit. Empty pieces miss this line. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Projection

open Excursion

def x : Cell := (-2,0)
def y : Cell := (-2,4)
def k : LineKey := (.horizontal,-2)
def S := [x,y]
def a : List Event := [(x,.west)]
def b : List Event := [(y,.west)]
def period := [a,[],b,a,[],b]
def word : Nat → List (List Event)
  | 0 => []
  | n+1 => period ++ word n

def whole := a++b++a++b

/-- Both sites read twice, so the alignment of the following
suffix is unchanged at both sites. -/
private theorem reset (c : Cell) (t : List Event) :
    pending (blank c) (exits c (whole++t)) = pending (blank c) (exits c t) := by
  by_cases hx : x = c
  · subst c
    have h : y ≠ x := by decide
    simp [whole,a,b,exits,h,pending,blank,show parity (0 : Symbol) = 0 by rfl,leftover]
  by_cases hy : y = c
  · subst c
    simp [whole,a,b,exits,hx,pending,blank,show parity (0 : Symbol) = 0 by rfl,leftover]
  simp [whole,a,b,exits,hx,hy]

private theorem skip (p r : List Event) (d : Nat) (bs : List (List Event)) :
    byAge false blank S k (whole++p) r d bs = byAge false blank S k p r d bs := by
  induction bs generalizing p r d with
  | nil => rfl
  | cons t ts ih =>
    have same (v : Int) (q : List Event) :
        firstMatches v blank S k (whole++q) t = firstMatches v blank S k q t := by
      unfold firstMatches
      simp only [reset]
    have sameC : carried blank S k (whole++p) r t = carried blank S k p r t := by
      have eq : carriedAt blank k (whole++p) r t = carriedAt blank k p r t := by
        funext c
        simp only [carriedAt,matchAt,reset]
      rw [carried,eq]; rfl
    rw [byAge,byAge,List.append_assoc whole p r,sameC]
    cases contact k t <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,entry,same,ih]

def earn (bs : List (List Event)) := byAge false blank S k [] [] 0 bs

private theorem cycle (bs : List (List Event)) :
    earn (period++bs) = 2 + byAge false blank S k (a++b++a) b 0 bs := by
  let rest := byAge false blank S k (a++b++a) b 0 bs
  change 0 + (0 + (0 + (1 + (0 + (1 + rest))))) = 2 + rest
  omega

private theorem step_again (ts : List (List Event)) :
    byAge false blank S k (a++b++a) b 0 (a::ts) = earn (a::ts) := by
  change 0 + byAge false blank S k (whole++[]) a 0 ts =
    0 + byAge false blank S k [] a 0 ts
  rw [skip]

theorem gain (n : Nat) :
    sumAge false blank S [k] (word n) = 2*n := by
  have e (l : Nat) : earn (word l) = 2*l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [word,cycle]
      have eq : byAge false blank S k (a++b++a) b 0 (word l) = earn (word l) := by
        cases l with
        | zero => rfl
        | succ l => exact step_again _
      rw [eq,ih]
      omega
  have tol : tolerance S k = 0 := by decide
  simpa [sumAge,tol,earn] using e n

theorem footprint (n : Nat) : touched (word (n+1)).flatten = S := by
  have tail (l : Nat) : ∀ c ∈ ((word l).flatten.map Prod.fst), c ∈ S := by
    induction l with
    | zero => simp [word]
    | succ l ih =>
      rw [word,List.flatten_append,List.map_append]
      intro c mem
      rcases List.mem_append.mp mem with head|rest
      · simp [period,a,b,S] at head ⊢
        grind
      · exact ih c rest
  rw [word,List.flatten_append,touched,List.map_append]
  suffices ∀ ds : List Cell, (∀ c ∈ ds, c ∈ S) →
      ((period.flatten.map Prod.fst)++ds).eraseDups = S from this _ (tail n)
  intro ds
  change _ → List.eraseDupsBy.loop (· == ·) ds [y,x] = S
  induction ds with
  | nil => intros; rfl
  | cons c ds ih =>
    intro sub
    have h := sub c (by simp)
    have t := ih (fun z hz => sub z (List.mem_cons_of_mem c hz))
    simp [S] at h
    rcases h with rfl|rfl <;> exact t

/-- Every n+2 periods violate the square inequality in this
projection. A statement about single-ant laps needs more geometry. -/
theorem obstruction (n : Nat) :
    let t := (word (n+2)).flatten
    let v := sumAge false blank (touched t) [k] (word (n+2))
    11*(pool 32 t).length < 5*(v*v) := by
  intro t v
  have size : (pool 32 t).length ≤ 2 := by
    unfold pool t
    rw [footprint]
    exact List.length_filter_le _ S
  have eq : v = 2*(n+2) := by unfold v t; rw [footprint,gain]
  have lo : 4 ≤ v := by omega
  have sq := Nat.mul_le_mul lo lo
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Projection

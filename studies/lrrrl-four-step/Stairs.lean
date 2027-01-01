import Std
namespace Stair
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

-- The slots of a complete RRR group are in chronological order.
def rights : Nat → List (List Nat)
  | 0 => [[0,0,0]]
  | 1 => [[0,0,1], [0,1,0], [1,0,0]]
  | 2 => [[1,1,0], [1,0,1], [0,1,1]]
  | 3 => [[1,1,1]]
  | _ => []

-- Each complete LRRRL group gives (first bit, R count, last bit).
-- All profiles used here end with one further L.
structure Site where
  groups : List (Nat × Nat × Nat)
  finalBit : Nat
deriving Inhabited

def choices (s : Site) : List (List Nat) :=
  s.groups.foldr (fun (a,c,b) rest =>
    (rights c).flatMap (fun r => rest.map (fun tail => [a] ++ r ++ [b] ++ tail)))
    [[s.finalBit]]

-- Edge ordinals are zero based. Visit ranks are one based, with zero for missing.
def rank (w : List Nat) (role : Nat) (enter : Bool) (ordinal : Nat) : Nat :=
  let hits := (List.range w.length).filter fun j =>
    let x := w[j]!
    let y := if j%5 == 0 || j%5 == 4 then 1-x else x
    if enter then (x == 1) == (role != 2) else (y == 1) == (role != 1)
  ((hits.map (· + 1))[ordinal]?).getD 0

structure Ring where
  deep : Bool
  first : Nat
  sites : List Site
  edges : List Nat

-- A certifying quadruple of edge ordinals is fixed before any R orders are chosen.
def localCheck (r : Ring) (i : Nat) (w : List Nat) : Bool :=
  let role := (if r.deep then 2 else 0) + i%2
  let a := rank w role true r.edges[(i+3)%4]!
  let b := rank w role false r.edges[i]!
  a != 0 && b != 0 &&
    (if i != r.first then a == b else if r.deep then a >= b else a <= b)

def check (r : Ring) : Bool :=
  r.sites.length == 4 && r.edges.length == 4 && r.first < 4 &&
  (List.range 4).all (fun i =>
    let ws := choices r.sites[i]!
    !ws.isEmpty && ws.all (localCheck r i))

theorem allOrders {r : Ring} (cert : check r = true)
    (i : Nat) (hi : i < 4) (w : List Nat) (hw : w ∈ choices r.sites[i]!) :
    localCheck r i w = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at cert
  have h := cert.2 i (List.mem_range.mpr hi)
  exact h.2 w hw

-- The ordering of the two visits at the starting site alone contradicts
-- the time equation once the three intermediate through events are supplied.
def endRank (r : Ring) (w : List Nat) :=
  rank w ((if r.deep then 2 else 0) + r.first%2) true r.edges[(r.first+3)%4]!
def startRank (r : Ring) (w : List Nat) :=
  rank w ((if r.deep then 2 else 0) + r.first%2) false r.edges[r.first]!

theorem impossibleTime {r : Ring} (cert : check r = true)
    (w : List Nat) (hw : w ∈ choices r.sites[r.first]!)
    (t : Nat → Nat) (ordered : ∀ a b, a ≤ b → t a ≤ t b)
    (T : Nat) (long : 4 < T)
    (chain : if r.deep then t (startRank r w) + 4 = t (endRank r w) + T
             else t (startRank r w) + 4 + T = t (endRank r w)) : False := by
  have small : r.first < 4 := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at cert
    exact cert.1.2
  have f := allOrders cert r.first small w hw
  by_cases h : r.deep = true
  · simp [h] at chain
    have bad : startRank r w ≤ endRank r w := by
      simp [localCheck, h] at f
      simpa [startRank, endRank, h] using f.2
    have u := ordered _ _ bad
    omega
  · simp [h] at chain
    have bad : endRank r w ≤ startRank r w := by
      simp [localCheck, h] at f
      simpa [startRank, endRank, h] using f.2
    have u := ordered _ _ bad
    omega

#print axioms impossibleTime

-- Case 1, record 37, row 53, 10 individual words.
def case1 : Ring := ⟨false, 0, [
    ⟨[(1, 3, 1), (0, 2, 1)], 0⟩,
    ⟨[(1, 0, 1), (0, 0, 1), (0, 2, 1)], 1⟩,
    ⟨[(0, 3, 0), (1, 3, 0), (1, 3, 1)], 0⟩,
    ⟨[(1, 1, 1), (1, 3, 0), (1, 3, 1)], 1⟩], [5, 10, 11, 6]⟩
theorem blocked1 : check case1 = true := by decide +kernel
#print axioms blocked1

-- Case 2, record 43, row 61, 10 individual words.
def case2 : Ring := ⟨false, 0, [
    ⟨[(0, 3, 0), (1, 3, 0), (1, 3, 1)], 0⟩,
    ⟨[(1, 1, 1), (1, 3, 0), (1, 3, 1)], 1⟩,
    ⟨[(1, 3, 1), (0, 2, 1)], 0⟩,
    ⟨[(1, 0, 1), (0, 0, 1), (0, 2, 1)], 1⟩], [11, 6, 5, 10]⟩
theorem blocked2 : check case2 = true := by decide +kernel
#print axioms blocked2

-- Case 3, record 38, row 54, 18 individual words.
def case3 : Ring := ⟨false, 0, [
    ⟨[(1, 2, 1), (0, 2, 1)], 0⟩,
    ⟨[(0, 0, 1), (0, 0, 1), (0, 2, 1)], 1⟩,
    ⟨[(0, 2, 0), (1, 3, 0), (1, 3, 1)], 0⟩,
    ⟨[(0, 1, 1), (1, 3, 0), (1, 3, 1)], 1⟩], [4, 9, 10, 5]⟩
theorem blocked3 : check case3 = true := by decide +kernel
#print axioms blocked3

-- Case 4, record 44, row 63, 18 individual words.
def case4 : Ring := ⟨false, 0, [
    ⟨[(0, 2, 0), (1, 3, 0), (1, 3, 1)], 0⟩,
    ⟨[(0, 1, 1), (1, 3, 0), (1, 3, 1)], 1⟩,
    ⟨[(1, 2, 1), (0, 2, 1)], 0⟩,
    ⟨[(0, 0, 1), (0, 0, 1), (0, 2, 1)], 1⟩], [10, 5, 4, 9]⟩
theorem blocked4 : check case4 = true := by decide +kernel
#print axioms blocked4

-- Case 5, record 5, row 11, 4 individual words.
def case5 : Ring := ⟨false, 0, [
    ⟨[(0, 3, 1), (0, 0, 1)], 1⟩,
    ⟨[(0, 3, 0), (1, 0, 0)], 1⟩,
    ⟨[(0, 0, 0), (0, 3, 1)], 1⟩,
    ⟨[(0, 3, 1), (1, 0, 0)], 1⟩], [3, 0, 3, 0]⟩
theorem blocked5 : check case5 = true := by decide +kernel
#print axioms blocked5

-- Case 6, record 27, row 38, 30 individual words.
def case6 : Ring := ⟨false, 1, [
    ⟨[(1, 2, 0), (1, 1, 1)], 0⟩,
    ⟨[(0, 2, 1), (0, 1, 0)], 1⟩,
    ⟨[(1, 2, 1), (0, 0, 1), (0, 0, 0)], 0⟩,
    ⟨[(0, 1, 1), (0, 2, 1)], 1⟩], [1, 2, 1, 2]⟩
theorem blocked6 : check case6 = true := by decide +kernel
#print axioms blocked6

-- Case 7, record 33, row 47, 30 individual words.
def case7 : Ring := ⟨false, 3, [
    ⟨[(1, 2, 1), (0, 0, 1), (0, 0, 0)], 0⟩,
    ⟨[(0, 1, 1), (0, 2, 1)], 1⟩,
    ⟨[(1, 2, 0), (1, 1, 1)], 0⟩,
    ⟨[(0, 2, 1), (0, 1, 0)], 1⟩], [1, 2, 1, 2]⟩
theorem blocked7 : check case7 = true := by decide +kernel
#print axioms blocked7

-- Case 8, record 8, row 12, 4 individual words.
def case8 : Ring := ⟨false, 1, [
    ⟨[(0, 0, 0), (0, 3, 1)], 1⟩,
    ⟨[(0, 3, 1), (1, 0, 0)], 1⟩,
    ⟨[(0, 3, 1), (0, 0, 1)], 1⟩,
    ⟨[(0, 3, 0), (1, 0, 0)], 1⟩], [3, 2, 3, 0]⟩
theorem blocked8 : check case8 = true := by decide +kernel
#print axioms blocked8

-- Case 9, record 41, row 58, 18 individual words.
def case9 : Ring := ⟨true, 0, [
    ⟨[(1, 2, 0), (0, 0, 1), (0, 0, 0)], 0⟩,
    ⟨[(1, 2, 1), (0, 2, 1)], 0⟩,
    ⟨[(1, 3, 0), (1, 3, 0), (1, 1, 0)], 0⟩,
    ⟨[(0, 2, 0), (1, 3, 0), (1, 3, 1)], 0⟩], [1, 0, 3, 4]⟩
theorem blocked9 : check case9 = true := by decide +kernel
#print axioms blocked9

-- Case 10, record 47, row 67, 18 individual words.
def case10 : Ring := ⟨true, 0, [
    ⟨[(1, 3, 0), (1, 3, 0), (1, 1, 0)], 0⟩,
    ⟨[(0, 2, 0), (1, 3, 0), (1, 3, 1)], 0⟩,
    ⟨[(1, 2, 0), (0, 0, 1), (0, 0, 0)], 0⟩,
    ⟨[(1, 2, 1), (0, 2, 1)], 0⟩], [0, 1, 2, 1]⟩
theorem blocked10 : check case10 = true := by decide +kernel
#print axioms blocked10

-- Case 11, record 42, row 60, 10 individual words.
def case11 : Ring := ⟨true, 0, [
    ⟨[(0, 2, 0), (0, 0, 1), (0, 0, 0)], 0⟩,
    ⟨[(1, 3, 1), (0, 2, 1)], 0⟩,
    ⟨[(0, 3, 0), (1, 3, 0), (1, 1, 0)], 0⟩,
    ⟨[(0, 3, 0), (1, 3, 0), (1, 3, 1)], 0⟩], [2, 1, 4, 5]⟩
theorem blocked11 : check case11 = true := by decide +kernel
#print axioms blocked11

-- Case 12, record 48, row 68, 10 individual words.
def case12 : Ring := ⟨true, 0, [
    ⟨[(0, 3, 0), (1, 3, 0), (1, 1, 0)], 0⟩,
    ⟨[(0, 3, 0), (1, 3, 0), (1, 3, 1)], 0⟩,
    ⟨[(0, 2, 0), (0, 0, 1), (0, 0, 0)], 0⟩,
    ⟨[(1, 3, 1), (0, 2, 1)], 0⟩], [1, 2, 3, 2]⟩
theorem blocked12 : check case12 = true := by decide +kernel
#print axioms blocked12

#print axioms allOrders
end Stair

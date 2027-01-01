import Std
namespace Twelve
abbrev Row := List Nat
def val (i : Nat) : Int := ((min (i/2) 16066108 : Nat) : Int) - 8033054
def high (i : Nat) := i%2
def sum (xs : Row) := (xs.map val).sum
def mixed (xs : Row) : Nat := if (xs.map high).sum % 4 = 0 then 0 else 1
def slot (n : Nat) := n % 100000000
def two (n : Nat) := [slot n,slot (n/100000000)]
def four (n : Nat) := two n ++ two (n/10000000000000000)
def roomTest (n : Nat) := decide (999245 * (mixed (four n) : Int) ≤ sum (four n))
def pairTest (n : Nat) := decide (sum (two n) ≤ 0)
def test (base : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => true
  | i+1,n => f (n%base) && test base f i (n/base)

-- Each block contains 100 quadruples or 100 pairs (zero padding is allowed).
-- A slot carries twice the biased score plus its heavy bit.
def decode (base : Nat) (read : Nat → Row) : Nat → Nat → List Row
  | 0,_ => []
  | i+1,n => read (n%base) :: decode base read i (n/base)

def blockRooms := decode 100000000000000000000000000000000 four 100
def blockPairs := decode 10000000000000000 two 100
def checkedRooms := test 100000000000000000000000000000000 roomTest 100
def checkedPairs := test 10000000000000000 pairTest 100

theorem checkSound {base : Nat} {read : Nat → Row} {f : Nat → Bool} {P : Row → Prop}
    (h : ∀ i, f i = true → P (read i)) (k n : Nat)
    (ok : test base f k n = true) (x : Row) (mem : x ∈ decode base read k n) : P x := by
  induction k generalizing n with
  | zero => simp [decode] at mem
  | succ k ih =>
    simp only [test,Bool.and_eq_true] at ok
    simp only [decode,List.mem_cons] at mem
    rcases mem with rfl|e
    · exact h _ ok.1
    exact ih _ ok.2 e

structure Blocks (f : Nat → Bool) where
  nums : List Nat
  ok : nums.all f = true

def expand {f : Nat → Bool} (read : Nat → List Row) (blocks : List (Blocks f)) :=
  blocks.flatMap fun b => b.nums.flatMap read

theorem included {f : Nat → Bool} {read : Nat → List Row} {bs : List (Blocks f)}
    {x : Row} (h : x ∈ expand read bs) : ∃ n, f n = true ∧ x ∈ read n := by
  obtain ⟨b,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨n,hn,e⟩ := List.mem_flatMap.mp m
  exact ⟨n,List.all_eq_true.mp b.ok n hn,e⟩

theorem oneBound (i : Nat) : val i ≤ 8033054 := by
  unfold val
  omega
end Twelve

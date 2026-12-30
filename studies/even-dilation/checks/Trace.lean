import EvenDilation
open TurmiteLean.EvenDilation TurmiteLean.Highways

/-- Times up to `n` at which the blank walker is at the origin facing north, by direct execution. -/
def homes (w : Word) (n : Nat) : List Nat := Id.run do
  let mut s := blank
  let mut out := []
  for t in [0:n+1] do
    if pose s == home then out := t :: out
    s := step w s
  return out.reverse

#eval homes llrr 300
#eval homes LLLLRRRR 600
#eval homes ⟨[.right,.left,.left,.right], by decide⟩ 200
#eval homes RRLLLLRR 400

import Drive

/-! Prescribed starts, compulsory returns on x=-1, physical LLRRL moves.
Check every old colour, coordinate and heading in the exterior with a
fixed-base code. No recording of positions on x=-2, no motion there.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace TurmiteLean.Highways.Lift
open Memory Short Drive

def number : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def go : Nat → Cell → Side → Nat → List Int → Nat → Option (Nat × Nat)
  | 0, (x,y), d, b, rows, code =>
    if x = -1 ∧ y = 4 ∧ d = .west ∧ rows = [] then some (b,code) else none
  | n+1, (x,y), d, b, rows, code =>
    if x < -1 ∨ x ≥ 2 ∨ y < -8 ∨ y ≥ 18 then none
    else if 0 ≤ x ∧ (y < 0 ∨ y ≥ 8) then none
    else
      let i := 26*(x+1).toNat+(y+8).toNat
      let a := atIndex b i
      let e := Parity.turn (letter LLRRL a) d
      let z := b - a*5^i + ((a+1)%5)*5^i
      let code' := if 0 ≤ x then
        code*320+160*x.toNat+20*y.toNat+5*number d+a else code
      let q := neighbour (x,y) e
      if q.1 = -2 ∧ e = .west then
        match rows with
        | [] => none
        | r::rs => go n (-1,r) .east z rs code'
      else go n q e z rows code'
def run (n : Nat) : List Int → Option (Nat × Nat)
  | [] => none
  | r::rs => go n (-1,r) .east 0 rs 1

def layer (b x : Nat) (f : Int → Int) :=
    ((List.range 26).map fun i => f (charge (atIndex b (26*x+i)))).sum
def gross (b : Nat) := layer b 0 fun v => max 0 (-v)
def losses (b : Nat) := (layer b 0 id,layer b 1 id,layer b 2 id)

def exterior : Nat := 3881721928211959565539854816787496568258747015309580509052970241287827620646329182959714256876701742437383444929065001514896415708094430848554420673875770001443322592821590839953691807464947124791483998892652333940865367754275180781523413969951127090424939263991063791453

def starts198 : List Int := [0, 2, 2, 4, 4, 4, 4, 2, 0, 2, 2, 6, 6, 6, 6, 4, 4, 4, 4, 4, 2, 2, 8, 8, 8, 8, 6, 6, 6, 6, 6, 4, 4, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 6, 6, -2, -2, 0, 0, 0, 0, 0, -4, -4, -2, -2, -2, -2, -2, 0, 0, 0, 0, 0, -6, -6, -4, -4, -4, -4, -4, -2, -2, -2, -2, -2, 0, 0, 0, 2, 2, 2, 2, 2, 6, 6, -8, -8, -6, -6, -6, -6, -6, -4, -4, -4, -4, -4, -2, -2, -2, -2, -2, 2, 0, 0, 2, 4, 4, 4, 4, 4, 2, 2, 0, 2, 2, 2, 4, 2, 2, 4, 4, 4, 12, 12, 12, 12, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 4, 4, 4, 4, 4, 14, 14, 14, 14, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 4, 4, 4, 6, 6, 6, 4, 4, 6, 6, 4, 4, 4, 4, 2, 2, 2, 4, 4, 4, 4, 6]
def board198 : Nat := 203285305255818116338559193536673982965017936197
theorem witness198 : run 554 starts198 = some (board198,exterior) := by decide +kernel
theorem result198 : starts198.length = 198 ∧ starts198.all (fun r => r%2 == 0) = true ∧
    losses board198 = (-17,10,4) ∧ gross board198 = 39 := by decide +kernel

def starts202 : List Int := [0, 2, 2, 4, 4, 4, 4, 2, 0, 2, 2, 6, 6, 6, 6, 4, 4, 4, 4, 4, 2, 2, 8, 8, 8, 8, 6, 6, 6, 6, 6, 4, 4, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 6, 6, -2, -2, 0, 0, 0, 0, 0, -4, -4, -2, -2, -2, -2, -2, 0, 0, 0, 0, 0, -6, -6, -4, -4, -4, -4, -4, -2, -2, -2, -2, -2, 0, 0, 0, 2, 2, 2, 2, 2, 6, 6, -8, -8, -6, -6, -6, -6, -6, -4, -4, -4, -4, -4, -2, -2, -2, -2, -2, 2, 0, 0, 2, 4, 4, 4, 4, 4, 2, 2, 0, 2, 2, 2, 4, 2, 2, 4, 4, 4, 12, 12, 12, 12, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 4, 4, 4, 4, 4, 14, 14, 14, 14, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 6, 4, 4, 4, 6, 6, 6, 4, 4, 6, 6, 4, 4, 4, 4, 2, 2, 2, 4, 4, 4, 4, 16, 16, 16, 16, 6]
def board202 : Nat := 203285305255818116338559193537532289849783561197
theorem witness202 : run 562 starts202 = some (board202,exterior) := by decide +kernel
theorem result202 : starts202.length = 202 ∧ starts202.all (fun r => r%2 == 0) = true ∧
    losses board202 = (-13,10,4) ∧ gross board202 = 39 := by decide +kernel

end TurmiteLean.Highways.Lift

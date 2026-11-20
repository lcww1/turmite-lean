import TurmiteLean.Highways.LLRLLR
import TurmiteLean.Highways.LLLRLLLR
import TurmiteLean.Highways.PackedReplay

/-!
# Blank highways of the 86 atlas prefix families

Each named entry contains proofs for its literal opening, start, period and signed
displacement. An entry's `blank_highway` applies to every finite suffix and
every copy and phase of the first block. Its `period_dvd` gives least period.
-/

namespace TurmiteLean.Highways.Atlas
open PrefixCertificate

structure Entry extends Pattern where
  checked : Checked toPattern
  period_dvd (suffix : List Rotor) (s p : Nat) (dx : Int)
    (translates : ∀ t, s ≤ t → (toPattern.trace suffix (t+p)).cell.1 =
      (toPattern.trace suffix t).cell.1 + dx) : toPattern.period ∣ p

theorem Entry.blank_highway (e : Entry) (suffix : List Rotor) (k j : Nat) (hj : j < e.period) :
    e.trace suffix (e.start + e.period*k + j) = translate e.drift k (e.trace [] (e.start+j)) :=
  PrefixCertificate.blank_highway e.checked suffix k j hj

theorem Entry.same_trace_from_blank (e : Entry) (a b : List Rotor) (t : Nat) :
    e.trace a t = e.trace b t := PrefixCertificate.same_trace_from_blank e.checked a b t

theorem Entry.only_opening_read (e : Entry) (suffix : List Rotor) (t : Nat) :
    (e.trace suffix t).symbol < e.opening.turns.length := PrefixCertificate.only_opening_read e.checked suffix t

/-- Expand only nonempty uppercase L/R literals to physical turn words. -/
macro "turnWord!" s:str : term => do
  let cs := s.getString.toList
  if cs.isEmpty then Lean.Macro.throwErrorAt s "expected a nonempty turn word"
  let ts ← cs.toArray.mapM fun c => do
    match c with
    | 'L' => `(Rotor.left)
    | 'R' => `(Rotor.right)
    | _ => Lean.Macro.throwErrorAt s "expected an uppercase L/R turn word"
  `((⟨[$[$ts],*], by decide⟩ : Word))

private def certify (opening : Word) (start period : Nat) (drift : Cell)
    (ok : PackedReplay.accepts ⟨opening,start,period,drift⟩ = true := by decide +kernel)
    (least : PackedReplay.primitive ⟨opening,start,period,drift⟩ = true := by decide +kernel) : Entry :=
  let h := PackedReplay.checked ok
  ⟨_, h, PrefixCertificate.period_dvd h (PackedReplay.primitiveX ok least)⟩

def LLRLLR : Entry := ⟨Highways.LLRLLR.pattern, Highways.LLRLLR.checked,
  Highways.LLRLLR.period_multiple_of_eighteen⟩
def LLLRLLLR : Entry := ⟨Highways.LLLRLLLR.pattern, Highways.LLLRLLLR.checked,
  Highways.LLLRLLLR.period_multiple_of_fifty_two⟩

-- Each row discharges both finite certificates in the kernel.
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def LLLLRLLLLR : Entry := certify (turnWord! "LLLLRLLLLR") 103 68 (-2, -2)
def LLLRRRLLLR : Entry := certify (turnWord! "LLLRRRLLLR") 99 38 (1, 1)
def LLLLLRLLLLLR : Entry := certify (turnWord! "LLLLLRLLLLLR") 127 84 (-2, -2)
def LLLLRRRLLLLR : Entry := certify (turnWord! "LLLLRRRLLLLR") 115 92 (2, 2)
def LLLRRLRLLLLR : Entry := certify (turnWord! "LLLRRLRLLLLR") 129 100 (2, 2)
def LLRRRLRLLRLRL : Entry := certify (turnWord! "LLRRRLRLLRLRL") 167 206 (-5, -5)
def LLRRRLRLLRRRL : Entry := certify (turnWord! "LLRRRLRLLRRRL") 118 42 (1, 1)
def LLRRRLRLRRRRL : Entry := certify (turnWord! "LLRRRLRLRRRRL") 118 38 (-1, -1)
def LRLRLRLRLRLLL : Entry := certify (turnWord! "LRLRLRLRLRLLL") 570 104 (2, 2)
def LLLLLLRLLLLLLR : Entry := certify (turnWord! "LLLLLLRLLLLLLR") 151 100 (-2, -2)
def LLLLLRLRRLLLLR : Entry := certify (turnWord! "LLLLLRLRRLLLLR") 159 58 (1, 1)
def LLLLLRRRLLLLLR : Entry := certify (turnWord! "LLLLLRRRLLLLLR") 131 108 (2, 2)
def LLLLRRLRLLLLLR : Entry := certify (turnWord! "LLLLRRLRLLLLLR") 145 58 (1, 1)
def LLLRLLRRLRRLLR : Entry := certify (turnWord! "LLLRLLRRLRRLLR") 80 96 (2, 2)
def LLLRRRLLRLRRRR : Entry := certify (turnWord! "LLLRRRLLRLRRRR") 181 104 (2, 2)
def LLRRLRLLLRRLLL : Entry := certify (turnWord! "LLRRLRLLLRRLLL") 297 42 (-1, -1)
def LLRRRLRLLRLRRL : Entry := certify (turnWord! "LLRRRLRLLRLRRL") 179 206 (-5, -5)
def LRLLRRLRLRRLRR : Entry := certify (turnWord! "LRLLRRLRLRRLRR") 479 148 (-2, 2)
def LRLRLRLLLRLLLR : Entry := certify (turnWord! "LRLRLRLLLRLLLR") 819 88 (-2, 2)
def LRLRLRLRLRLLRL : Entry := certify (turnWord! "LRLRLRLRLRLLRL") 872 104 (-2, -2)
def LRLRLRLRLRLLRR : Entry := certify (turnWord! "LRLRLRLRLRLLRR") 586 104 (2, 2)
def LRLRLRLRLRRRLL : Entry := certify (turnWord! "LRLRLRLRLRRRLL") 1097 104 (-2, 2)
def LRLRRLRRLLLLRR : Entry := certify (turnWord! "LRLRRLRRLLLLRR") 776 100 (-2, -2)
def LLLLRLRRLLRLRLL : Entry := certify (turnWord! "LLLLRLRRLLRLRLL") 175 116 (2, 2)
def LLLRLLRRLLRRLRR : Entry := certify (turnWord! "LLLRLLRRLLRRLRR") 265 128 (-2, -2)
def LLLRLLRRLRRLLLR : Entry := certify (turnWord! "LLLRLLRRLRRLLLR") 80 108 (2, 2)
def LLLRRRLLRLLRLRL : Entry := certify (turnWord! "LLLRRRLLRLLRLRL") 203 120 (2, 2)
def LLLRRRLLRLRLRRR : Entry := certify (turnWord! "LLLRRRLLRLRLRRR") 437 144 (2, 2)
def LLRRLRLLLRRLLRR : Entry := certify (turnWord! "LLRRLRLLLRRLLRR") 337 42 (-1, -1)
def LLRRLRLLLRRLRLL : Entry := certify (turnWord! "LLRRLRLLLRRLRLL") 301 42 (-1, -1)
def LLRRLRLLLRRLRLR : Entry := certify (turnWord! "LLRRLRLLLRRLRLR") 323 42 (-1, -1)
def LLRRRLRLLRLRRRR : Entry := certify (turnWord! "LLRRRLRLLRLRRRR") 195 206 (-5, -5)
def LLRRRLRLLRRRRLL : Entry := certify (turnWord! "LLRRRLRLLRRRRLL") 169 50 (1, 1)
def LRLRLRLLLLLRRLR : Entry := certify (turnWord! "LRLRLRLLLLLRRLR") 4031 88 (2, -2)
def LRLRLRLLLRLLRRL : Entry := certify (turnWord! "LRLRLRLLLRLLRRL") 824 88 (-2, -2)
def LRLRLRLRLRRRRRR : Entry := certify (turnWord! "LRLRLRLRLRRRRRR") 1489 192 (2, 2)
def LRLRLRRLLLRRLRR : Entry := certify (turnWord! "LRLRLRRLLLRRLRR") 684 468 (0, 8)
def LRLRLRRLRLLRLRL : Entry := certify (turnWord! "LRLRLRRLRLLRLRL") 1426 138 (3, -1)
def LRLRRLRRLLLLRLR : Entry := certify (turnWord! "LRLRRLRRLLLLRLR") 780 100 (-2, -2)
def LRLRRLRRRLRRLRL : Entry := certify (turnWord! "LRLRRLRRRLRRLRL") 1677 210 (1, 3)
def LLLLLLLRLLLLLLLR : Entry := certify (turnWord! "LLLLLLLRLLLLLLLR") 175 116 (-2, -2)
def LLLLLLRLRRLLLLLR : Entry := certify (turnWord! "LLLLLLRLRRLLLLLR") 175 132 (2, 2)
def LLLLLLRRRLLLLLLR : Entry := certify (turnWord! "LLLLLLRRRLLLLLLR") 147 124 (2, 2)
def LLLLLRLRLRLLLLLR : Entry := certify (turnWord! "LLLLLRLRLRLLLLLR") 193 148 (2, 2)
def LLLLLRRLRLLLLLLR : Entry := certify (turnWord! "LLLLLRRLRLLLLLLR") 161 132 (2, 2)
def LLLLLRRRRRLLLLLR : Entry := certify (turnWord! "LLLLLRRRRRLLLLLR") 189 140 (2, 2)
def LLLLRLRRLLRLLRLL : Entry := certify (turnWord! "LLLLRLRRLLRLLRLL") 227 120 (2, 2)
def LLLLRLRRLLRLRLRR : Entry := certify (turnWord! "LLLLRLRRLLRLRLRR") 271 128 (2, 2)
def LLLLRRLLRLLLLLLR : Entry := certify (turnWord! "LLLLRRLLRLLLLLLR") 171 132 (2, 2)
def LLLLRRRLLLRLRRRR : Entry := certify (turnWord! "LLLLRRRLLLRLRRRR") 217 124 (2, 2)
def LLLLRRRLLLRRLRLR : Entry := certify (turnWord! "LLLLRRRLLLRRLRLR") 183 124 (-2, -2)
def LLLRLLRRLLRRLRLL : Entry := certify (turnWord! "LLLRLLRRLLRRLRLL") 273 128 (-2, -2)
def LLLRLLRRLRRLLLLL : Entry := certify (turnWord! "LLLRLLRRLRRLLLLL") 80 112 (2, 2)
def LLLRRRLLRLLRLRRL : Entry := certify (turnWord! "LLLRRRLLRLLRLRRL") 203 124 (2, 2)
def LLRRLRLLLRRLLRLL : Entry := certify (turnWord! "LLRRLRLLLRRLLRLL") 389 42 (1, 1)
def LLRRLRLLLRRLRRLL : Entry := certify (turnWord! "LLRRLRLLLRRLRRLL") 337 42 (-1, -1)
def LLRRLRLLLRRLRRLR : Entry := certify (turnWord! "LLRRLRLLLRRLRRLR") 359 42 (-1, -1)
def LLRRRLRLLRLRRRLL : Entry := certify (turnWord! "LLRRRLRLLRLRRRLL") 304 206 (5, 5)
def LLRRRLRLLRRRRLRR : Entry := certify (turnWord! "LLRRRLRLLRRRRLRR") 185 50 (1, 1)
def LLRRRLRLRLLRRRLL : Entry := certify (turnWord! "LLRRRLRLRLLRRRLL") 201 442 (7, 7)
def LLRRRLRLRLRRLRLL : Entry := certify (turnWord! "LLRRRLRLRLRRLRLL") 197 252 (4, 4)
def LLRRRLRLRRRRRLLR : Entry := certify (turnWord! "LLRRRLRLRRRRRLLR") 308 38 (1, 1)
def LRLRLRLLLLLLRLLL : Entry := certify (turnWord! "LRLRLRLLLLLLRLLL") 1686 88 (-2, -2)
def LRLRLRLLLLLLRRLR : Entry := certify (turnWord! "LRLRLRLLLLLLRRLR") 3999 88 (2, -2)
def LRLRLRLLLLLRRLLL : Entry := certify (turnWord! "LRLRLRLLLLLRRLLL") 3167 88 (2, -2)
def LRLRLRLLLLRRLLLR : Entry := certify (turnWord! "LRLRLRLLLLRRLLLR") 2652 88 (-2, -2)
def LRLRLRLLLLRRLLRR : Entry := certify (turnWord! "LRLRLRLLLLRRLLRR") 755 88 (2, 2)
def LRLRLRLLLLRRLRRL : Entry := certify (turnWord! "LRLRLRLLLLRRLRRL") 755 88 (2, 2)
def LRLRLRLLLLRRRLLL : Entry := certify (turnWord! "LRLRLRLLLLRRRLLL") 640 88 (-2, -2)
def LRLRLRLLLRLRRRRR : Entry := certify (turnWord! "LRLRLRLLLRLRRRRR") 1628 88 (-2, 2)
def LRLRLRLLLRRLLRRR : Entry := certify (turnWord! "LRLRLRLLLRRLLRRR") 1830 88 (2, 2)
def LRLRLRLRLLRLRRRR : Entry := certify (turnWord! "LRLRLRLRLLRLRRRR") 1117 108 (-2, 2)
def LRLRLRLRLLRRLLLL : Entry := certify (turnWord! "LRLRLRLRLLRRLLLL") 849 108 (-2, 2)
def LRLRLRLRLLRRLRLL : Entry := certify (turnWord! "LRLRLRLRLLRRLRLL") 896 108 (-2, -2)
def LRLRLRLRLLRRRLLL : Entry := certify (turnWord! "LRLRLRLRLLRRRLLL") 873 108 (2, -2)
def LRLRLRLRLLRRRRLL : Entry := certify (turnWord! "LRLRLRLRLLRRRRLL") 880 108 (-2, -2)
def LRLRLRLRLRLRRLLR : Entry := certify (turnWord! "LRLRLRLRLRLRRLLR") 1383 104 (2, 2)
def LRLRLRLRLRLRRRLR : Entry := certify (turnWord! "LRLRLRLRLRLRRRLR") 670 104 (2, 2)
def LRLRLRRLRLLRLRRR : Entry := certify (turnWord! "LRLRLRRLRLLRLRRR") 1430 138 (3, -1)
def LRLRLRRLRRLRLLRL : Entry := certify (turnWord! "LRLRLRRLRRLRLLRL") 3326 320 (-4, -4)
def LRLRRLRRLLLLRLLR : Entry := certify (turnWord! "LRLRRLRRLLLLRLLR") 784 100 (-2, -2)
def LRLRRLRRLRRLLRRL : Entry := certify (turnWord! "LRLRRLRRLRRLLRRL") 408 556 (6, 4)
def LRLRRLRRRLRRLRRL : Entry := certify (turnWord! "LRLRRLRRRLRRLRRL") 1681 210 (1, 3)
def LRRRLLRLRLLLLLLL : Entry := certify (turnWord! "LRRRLLRLRLLLLLLL") 201 80 (2, 2)

/-- The retained atlas rows, sorted by opening length and then lexicographically. -/
def entries : List Entry := [
  LLRLLR, LLLRLLLR, LLLLRLLLLR, LLLRRRLLLR,
  LLLLLRLLLLLR, LLLLRRRLLLLR, LLLRRLRLLLLR, LLRRRLRLLRLRL,
  LLRRRLRLLRRRL, LLRRRLRLRRRRL, LRLRLRLRLRLLL, LLLLLLRLLLLLLR,
  LLLLLRLRRLLLLR, LLLLLRRRLLLLLR, LLLLRRLRLLLLLR, LLLRLLRRLRRLLR,
  LLLRRRLLRLRRRR, LLRRLRLLLRRLLL, LLRRRLRLLRLRRL, LRLLRRLRLRRLRR,
  LRLRLRLLLRLLLR, LRLRLRLRLRLLRL, LRLRLRLRLRLLRR, LRLRLRLRLRRRLL,
  LRLRRLRRLLLLRR, LLLLRLRRLLRLRLL, LLLRLLRRLLRRLRR, LLLRLLRRLRRLLLR,
  LLLRRRLLRLLRLRL, LLLRRRLLRLRLRRR, LLRRLRLLLRRLLRR, LLRRLRLLLRRLRLL,
  LLRRLRLLLRRLRLR, LLRRRLRLLRLRRRR, LLRRRLRLLRRRRLL, LRLRLRLLLLLRRLR,
  LRLRLRLLLRLLRRL, LRLRLRLRLRRRRRR, LRLRLRRLLLRRLRR, LRLRLRRLRLLRLRL,
  LRLRRLRRLLLLRLR, LRLRRLRRRLRRLRL, LLLLLLLRLLLLLLLR, LLLLLLRLRRLLLLLR,
  LLLLLLRRRLLLLLLR, LLLLLRLRLRLLLLLR, LLLLLRRLRLLLLLLR, LLLLLRRRRRLLLLLR,
  LLLLRLRRLLRLLRLL, LLLLRLRRLLRLRLRR, LLLLRRLLRLLLLLLR, LLLLRRRLLLRLRRRR,
  LLLLRRRLLLRRLRLR, LLLRLLRRLLRRLRLL, LLLRLLRRLRRLLLLL, LLLRRRLLRLLRLRRL,
  LLRRLRLLLRRLLRLL, LLRRLRLLLRRLRRLL, LLRRLRLLLRRLRRLR, LLRRRLRLLRLRRRLL,
  LLRRRLRLLRRRRLRR, LLRRRLRLRLLRRRLL, LLRRRLRLRLRRLRLL, LLRRRLRLRRRRRLLR,
  LRLRLRLLLLLLRLLL, LRLRLRLLLLLLRRLR, LRLRLRLLLLLRRLLL, LRLRLRLLLLRRLLLR,
  LRLRLRLLLLRRLLRR, LRLRLRLLLLRRLRRL, LRLRLRLLLLRRRLLL, LRLRLRLLLRLRRRRR,
  LRLRLRLLLRRLLRRR, LRLRLRLRLLRLRRRR, LRLRLRLRLLRRLLLL, LRLRLRLRLLRRLRLL,
  LRLRLRLRLLRRRLLL, LRLRLRLRLLRRRRLL, LRLRLRLRLRLRRLLR, LRLRLRLRLRLRRRLR,
  LRLRLRRLRLLRLRRR, LRLRLRRLRRLRLLRL, LRLRRLRRLLLLRLLR, LRLRRLRRLRRLLRRL,
  LRLRRLRRRLRRLRRL, LRRRLLRLRLLLLLLL]

theorem entries_length : entries.length = 86 := rfl

theorem distinct_openings : (entries.map (fun e => e.opening.turns)).Nodup := by decide +kernel

end TurmiteLean.Highways.Atlas

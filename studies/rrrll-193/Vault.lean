import Tiles

/- Each row of the local potential has index 5 * phase B + phase A.
The six transition inequalities and both boundary estimates are checked by the kernel. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

inductive Zone | west | east | middle deriving DecidableEq
def debit : Zone → ℤ
  | .east => -12
  | _ => 12
def credit : Zone → ℤ
  | .west => 12
  | _ => -12
def prize : Zone → ℤ
  | .middle => 94
  | _ => 0
def charge (l : Turn) : ℤ := if l = .L then -36 else 26

/-- Modes 0 to 4 are rest, B from A, Z from B, Y from Z and A from Y.
The value 1000 marks an unreachable configuration. -/
def value (k : Zone) (b a m : Fin 5) : ℤ :=
  let row : List ℤ := match k, m.val with
    | .west, 0 => [0, 14, 28, 42, 1000, 36, 50, 64, 78, 1000, 72, 86, 100, 114, 1000, 108, 122, 136, 150, 1000, 1000, 1000, 1000, 1000, 78]
    | .west, 1 => [1000, 1000, 1000, 1000, 6, 1000, 1000, 1000, 1000, 42, 1000, 1000, 1000, 1000, 78, 1000, 1000, 1000, 1000, 114, 42, 162, 176, 190, 1000]
    | .west, 2 => [1000, 1000, 1000, 1000, 54, 1000, 1000, 1000, 1000, 32, 1000, 1000, 1000, 1000, 68, 1000, 1000, 1000, 1000, 104, 84, 98, 112, 126, 1000]
    | .west, 3 => [1000, 1000, 1000, 1000, 80, 1000, 1000, 1000, 1000, 58, 1000, 1000, 1000, 1000, 94, 1000, 1000, 1000, 1000, 130, 110, 124, 138, 152, 1000]
    | .west, _ => [1000, 1000, 1000, 1000, 106, 1000, 1000, 1000, 1000, 84, 1000, 1000, 1000, 1000, 120, 1000, 1000, 1000, 1000, 156, 136, 150, 164, 178, 1000]
    | .east, 0 => [0, 36, 72, 108, 1000, 14, 50, 86, 122, 1000, 28, 64, 100, 136, 1000, 42, 78, 114, 150, 1000, 1000, 1000, 1000, 1000, 78]
    | .east, 1 => [1000, 1000, 1000, 1000, 72, 1000, 1000, 1000, 1000, 86, 1000, 1000, 1000, 1000, 100, 1000, 1000, 1000, 1000, 114, 42, 72, 108, 144, 1000]
    | .east, 2 => [1000, 1000, 1000, 1000, 30, 1000, 1000, 1000, 1000, 98, 1000, 1000, 1000, 1000, 112, 1000, 1000, 1000, 1000, 126, -6, 30, 66, 102, 1000]
    | .east, 3 => [1000, 1000, 1000, 1000, 56, 1000, 1000, 1000, 1000, 124, 1000, 1000, 1000, 1000, 138, 1000, 1000, 1000, 1000, 152, 20, 56, 92, 128, 1000]
    | .east, _ => [1000, 1000, 1000, 1000, 82, 1000, 1000, 1000, 1000, 150, 1000, 1000, 1000, 1000, 164, 1000, 1000, 1000, 1000, 178, 46, 82, 118, 154, 1000]
    | .middle, 0 => [0, 38, 76, 114, 1000, 38, 76, 114, 152, 1000, 76, 114, 152, 190, 1000, 114, 152, 190, 228, 1000, 1000, 1000, 1000, 1000, 138]
    | .middle, 1 => [1000, 1000, 1000, 1000, 78, 1000, 1000, 1000, 1000, 116, 1000, 1000, 1000, 1000, 154, 1000, 1000, 1000, 1000, 192, 102, 74, 112, 150, 1000]
    | .middle, 2 => [1000, 1000, 1000, 1000, 114, 1000, 1000, 1000, 1000, 104, 1000, 1000, 1000, 1000, 142, 1000, 1000, 1000, 1000, 180, 90, 128, 166, 204, 1000]
    | .middle, 3 => [1000, 1000, 1000, 1000, 46, 1000, 1000, 1000, 1000, 36, 1000, 1000, 1000, 1000, 74, 1000, 1000, 1000, 1000, 112, 22, 60, 98, 136, 1000]
    | .middle, _ => [1000, 1000, 1000, 1000, 72, 1000, 1000, 1000, 1000, 62, 1000, 1000, 1000, 1000, 100, 1000, 1000, 1000, 1000, 138, 48, 86, 124, 162, 1000]
  row[b.val * 5 + a.val]?.getD 1000

def Good (k : Zone) (b a m : Fin 5) : Prop := value k b a m < 1000
instance (k : Zone) (b a m : Fin 5) : Decidable (Good k b a m) := by unfold Good; infer_instance

def stepOK (k : Zone) (b a m b' a' m' : Fin 5) (w : ℤ) : Prop :=
  Good k b a m → Good k b' a' m' ∧ value k b' a' m' ≤ value k b a m + w
instance (k : Zone) (b a m b' a' m' : Fin 5) (w : ℤ) :
    Decidable (stepOK k b a m b' a' m' w) := by unfold stepOK; infer_instance

set_option maxRecDepth 12000
theorem rule0 (k : Zone) : ∀ b a : Fin 5,
    stepOK k b a 0 (b+1) a (if RRRLL b = .L then 2 else 0) (charge (RRRLL b) + debit k) := by
  cases k <;> decide +kernel
theorem rule1 (k : Zone) : ∀ b a : Fin 5,
    stepOK k b a 1 (b+1) a (if RRRLL b = .L then 0 else 2) (charge (RRRLL b)) := by
  cases k <;> decide +kernel
theorem rule2 (k : Zone) : ∀ b a : Fin 5,
    stepOK k b a 2 b a 3 (26 - prize k) := by
  cases k <;> decide +kernel
theorem rule3 (k : Zone) : ∀ b a : Fin 5,
    stepOK k b a 3 b a 4 26 := by
  cases k <;> decide +kernel
theorem rule4 (k : Zone) : ∀ b a : Fin 5,
    stepOK k b a 4 b (a+1) (if RRRLL a = .L then 0 else 1) (charge (RRRLL a) - if RRRLL a = .L then credit k else 0) := by
  cases k <;> decide +kernel
theorem rule5 (k : Zone) : ∀ b a : Fin 5,
    stepOK k b a 0 b (a+1) (if RRRLL a = .L then 1 else 0) (charge (RRRLL a) - if RRRLL a = .L then 0 else credit k) := by
  cases k <;> decide +kernel
theorem rule6 (k : Zone) : ∀ b a : Fin 5,
    0 ≤ value k b a 0 := by
  cases k <;> decide +kernel
theorem topValue : ∀ b a : Fin 5, 90 ≤ value .middle b a 2 := by decide +kernel
end WordAnt.Ridge

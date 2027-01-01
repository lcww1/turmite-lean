import SharpRows
import Lean
open Lean Meta
namespace WordAnt.Sharp

/- Translate a compact literal into ordinary constructor applications.
   This elaborator supplies data only. The kernel checks all obligations. -/
elab "rowData " data:str : term => do
  let nat := Lean.mkConst ``Nat
  let mut rs := #[]
  for line in data.getString.splitOn ";" do
    let [l,r] := line.splitOn ":" | throwError "bad row"
    let nums := fun (s : String) =>
      (s.splitOn " ").filterMap fun w => w.toNat?.map mkRawNatLit
    let c :: fs := nums l | throwError "missing credit"
    let facts ← mkListLit nat fs
    let next ← mkListLit nat (nums r)
    rs := rs.push (mkApp3 (Lean.mkConst ``Row.mk) c facts next)
  mkListLit (Lean.mkConst ``Row) rs.toList
end WordAnt.Sharp

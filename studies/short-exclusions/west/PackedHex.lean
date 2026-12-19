import Lean
open Lean Elab Term
private partial def readHex (b : ByteArray) (l r : Nat) : TermElabM Nat := do
  if r-l>12 then
    let m := (l+r)/2
    let a ← readHex b l m
    let c ← readHex b m r
    return (a <<< (4*(r-m))) + c
  let mut a := 0
  for i in [l:r] do
    let x := b[i]!.toNat
    if !(48≤x && x≤57 || 97≤x && x≤102) then throwError "bad hex digit"
    a := 16*a + (if x≤57 then x-48 else x-87)
  return a
elab "packed% " s:str : term => do
  let b := s.getString.toUTF8
  return mkRawNatLit (← readHex b 0 b.size)

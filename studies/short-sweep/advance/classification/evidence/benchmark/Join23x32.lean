import Part23x0
import Part23x1
import Part23x2
import Part23x3
import Part23x4
import Part23x5
import Part23x6
import Part23x7
import Part23x8
import Part23x9
import Part23x10
import Part23x11
import Part23x12
import Part23x13
import Part23x14
import Part23x15
import Part23x16
import Part23x17
import Part23x18
import Part23x19
import Part23x20
import Part23x21
import Part23x22
import Part23x23
import Part23x24
import Part23x25
import Part23x26
import Part23x27
import Part23x28
import Part23x29
import Part23x30
import Part23x31
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open Lean Elab Command TurmiteLean.Highways.SingleRight.KernelMachine

run_cmd do
  liftCoreM do
    let part (i : Nat) := Name.mkSimple s!"short{i}"
    let mut proof := mkConst (part 0)
    let a := (← getConstInfo (part 0)).type.getAppArgs
    let m := mkRawNatLit 21
    let s := mkRawNatLit 8192
    let mut t := a[3]!
    for i in [1:32] do
      let b := (← getConstInfo (part i)).type.getAppArgs
      let p := mkAppN (mkConst ``Quick.join) #[m,mkRawNatLit (i*8192),s,a[2]!,t,b[3]!,proof,mkConst (part i)]
      let goal := mkApp4 (mkConst ``Quick.Block) m (mkRawNatLit ((i+1)*8192)) a[2]! b[3]!
      let key := Name.mkSimple s!"chain32x{i}"
      addDecl (.thmDecl { name := key, levelParams := [], type := goal, value := p })
      t := b[3]!
      proof := mkConst key

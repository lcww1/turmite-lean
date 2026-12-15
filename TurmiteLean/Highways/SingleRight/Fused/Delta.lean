import TurmiteLean.Highways.SingleRight.Fused.Zip
import TurmiteLean.Highways.SingleRight.Fused.Step
import TurmiteLean.Highways.SingleRight.KernelChunks
import Lean.Elab.Command
import Lean.AddDecl

/-!
# Kernel-checked checkpoints

The command only proposes numerals and reflexivity proofs. Each equality of
successive states must reduce definitionally in the kernel. A mistaken proposal
prevents that declaration from being accepted. No runtime oracle is used.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Fast.Zip.Delta

open Lean Elab Command

theorem replay_sound (m n : Nat) (a b : Grid) (hm : Nat.ble m 4094 = true)
    (e : run m n a = b) : KernelMachine.iterate m n a = b := by
  rw [correct] at e
  suffices Fast.run m n a = KernelMachine.iterate m n a by exact this.symm.trans e
  clear e
  have h : m + 1 < 4096 := by rw [Nat.ble_eq] at hm; omega
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Fast.run,KernelMachine.iterate,Fast.same m a h,ih]

-- Each retained row is either a numeral, or a previously checked expression
-- XOR a shifted numeral. The sparse form is only a storage optimisation.
private structure Row where
  value : Nat
  term : Expr
  depth : Nat

private def rowExpr (r : Nat) (before : Option Row) (plain : Bool) : Row := Id.run do
  let full : Row := ⟨r, mkRawNatLit r, 0⟩
  if plain then return full
  let some prev := before | return full
  if prev.value == r then return prev
  if prev.depth ≥ 64 || r < 2^1024 then return full
  let d := prev.value ^^^ r
  let k := ((d ^^^ (d-1))+1).log2 - 1
  let patch := d >>> k
  if patch.log2 + 1024 ≥ r.log2 then return full
  let edit := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit patch) (mkRawNatLit k)
  return ⟨r, mkApp2 (mkConst ``Nat.xor) prev.term edit, prev.depth+1⟩

private abbrev Cache := Std.HashMap Int Row

private def rowsExpr (l : List Expr) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) n e)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

private def gridExpr (s : Grid) (prev : Cache) (plain : Bool) : Expr × Cache := Id.run do
  let h := match s.h with
    | .north => ``Side.north
    | .south => ``Side.south
    | .east => ``Side.east
    | .west => ``Side.west
  let y := match s.y with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let lo := rowExpr s.low prev[s.y]? plain
  let hi := rowExpr s.high prev[s.y+1]? plain
  let mut cache : Cache := ({} : Cache).insert s.y lo
  cache := cache.insert (s.y+1) hi
  let mut down := []
  let mut j := s.y-1
  for r in s.below do
    let a := rowExpr r prev[j]? plain
    cache := cache.insert j a
    down := a.term::down
    j := j-1
  let mut up := []
  j := s.y+2
  for r in s.above do
    let a := rowExpr r prev[j]? plain
    cache := cache.insert j a
    up := a.term::up
    j := j+1
  let t := mkAppN (mkConst ``Grid.mk) #[mkRawNatLit s.x, y, mkConst h, lo.term, hi.term,
    rowsExpr down.reverse, rowsExpr up.reverse, mkRawNatLit s.clock, toExpr s.ok]
  return (t,cache)

private def register (name : Name) (m n : Nat) (a b : Expr) (pf : Option Expr := none) :
    CoreM Unit := do
  let t := mkConst ``Grid
  let lhs := mkApp3 (mkConst ``run) (mkRawNatLit m) (mkRawNatLit n) a
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) t lhs b
  let proof := pf.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) t b)
  addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := proof })

/-!
## Persistent row names across module boundaries

Grid fields and ordinary theorems are transparent to the kernel. The previous
theorem's *type* determines the next input. A small reader recovers the row
numerals to propose the next calculation. Every link is checked again using
reflexivity and the ordinary transitivity lemma.
-/

private def nameRows (name : Name) (z : Grid) (cache : Cache) : CoreM (Expr × Cache) := do
  let mut acc := cache
  for (j,r) in cache.toList do
    if !r.term.isConst && r.value.log2 > 1024 then
      let key := name ++ Name.mkSimple (if j < 0 then "_neg" else "_pos") ++ Name.num .anonymous j.natAbs
      addDecl (.defnDecl {name := key, type := mkConst ``Nat, value := r.term, levelParams := [],
                          hints := .abbrev, safety := .safe})
      acc := acc.insert j {r with term := mkConst key}
  return gridExpr z acc false

private def numeral (e : Expr) : CoreM Nat := do
  let some n := e.rawNatLit? | throwError "expected a numeral"
  return n

private def unpatch (e : Expr) : Nat → CoreM (Nat × Nat)
  | 0 => throwError "unexpected row depth"
  | fuel+1 => do
    if e.isConst then
      let .defnInfo info ← getConstInfo e.constName! | throwError "expected a named row"
      return ← unpatch info.value fuel
    if e.isAppOfArity ``Nat.xor 2 then
      let args := e.getAppArgs
      let (before,d) ← unpatch args[0]! fuel
      unless args[1]!.isAppOfArity ``Nat.shiftLeft 2 do throwError "expected a shifted edit"
      let edit := args[1]!.getAppArgs
      let patch ← numeral edit[0]!
      let bits ← numeral edit[1]!
      if bits > 1000000 then throwError "oversize shift"
      return (before ^^^ (patch <<< bits),d+1)
    return (← numeral e,0)

private def restoreRow (cache : Cache) (j : Int) (term : Expr) : CoreM (Nat × Cache) := do
  let (r,d) ← unpatch term 256
  return (r,cache.insert j ⟨r,term,d⟩)

private def restoreRows (initial : Cache) (first stride : Int) (rows : Expr) :
    CoreM (List Nat × Cache) := do
  let mut cache := initial
  let mut j := first
  let mut acc := []
  let mut xs := rows
  for _ in [:65536] do
    if xs.isAppOfArity ``List.nil 1 then return (acc.reverse,cache)
    unless xs.isAppOfArity ``List.cons 3 do throwError "expected an explicit row stack"
    let args := xs.getAppArgs
    let (r,tmp) ← restoreRow cache j args[1]!
    cache := tmp
    acc := r::acc
    xs := args[2]!
    j := j+stride
  throwError "oversize row stack"

private def restore (g : Expr) : CoreM (Grid × Cache) := do
  unless g.isAppOfArity ``Grid.mk 9 do throwError "expected an explicit endpoint"
  let a := g.getAppArgs
  let x ← numeral a[0]!
  let y ← if a[1]!.isAppOfArity ``Int.ofNat 1 then do
      pure (Int.ofNat (← numeral a[1]!.appArg!))
    else if a[1]!.isAppOfArity ``Int.negSucc 1 then do
      pure (Int.negSucc (← numeral a[1]!.appArg!))
    else throwError "expected an integer"
  let h ← if a[2]!.isConstOf ``Side.north then pure Side.north
    else if a[2]!.isConstOf ``Side.south then pure Side.south
    else if a[2]!.isConstOf ``Side.east then pure Side.east
    else if a[2]!.isConstOf ``Side.west then pure Side.west
    else throwError "expected a heading"
  let (lo,c0) ← restoreRow {} y a[3]!
  let (hi,c1) ← restoreRow c0 (y+1) a[4]!
  let (below,c2) ← restoreRows c1 (y-1) (-1) a[5]!
  let (above,c3) ← restoreRows c2 (y+2) 1 a[6]!
  let t ← numeral a[7]!
  unless a[8]!.isConstOf ``Bool.true do throwError "invalid column guard"
  return (⟨x,y,h,lo,hi,below,above,t,true⟩,c3)


private def proveSegment (name : Name) (m chunk n : Nat) (s : Grid)
    (entry : Option (Expr × Cache) := none) (rolling : Bool := false) : CoreM Unit := do
  unless 0 < n && chunk > 0 do throwError "empty block"
  let mut z := s
  let (initial,cache0) := entry.getD (gridExpr z {} true)
  let mut cache := cache0
  let mut a := initial
  let mut last := name
  let mut i := 0
  for _ in [:((n+chunk-1)/chunk)] do
    let size := min chunk (n-i)
    z := KernelMachine.iterate m size z
    unless z.ok do throwError "column guard at {i+size}"
    let pair := gridExpr z cache (i+size == n && !rolling)
    let (b,tmp) ← if rolling && i+size == n then nameRows name z pair.2 else pure pair
    cache := tmp
    -- Internal helpers keep large transient states out of Lean's library
    -- suggestion index. Each declaration still goes through addDecl.
    let label := name ++ Name.mkSimple s!"_block{i}"
    register label m size a b
    if i > 0 then
      let joint := name ++ Name.mkSimple s!"_upto{i+size}"
      let proof := mkAppN (mkConst ``join) #[mkRawNatLit m,mkRawNatLit i,mkRawNatLit size,
        initial,a,b,mkConst last,mkConst label]
      register joint m (i+size) initial b (some proof)
      last := joint
    else last := label
    a := b
    i := i+size
    if i % 131072 == 0 then IO.eprintln s!"{name}: {i} of {n} right turns"
  let t := mkConst ``Grid
  let lhs := mkApp3 (mkConst ``KernelMachine.iterate) (mkRawNatLit m) (mkRawNatLit n) initial
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) t lhs a
  let valid := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let proof := mkAppN (mkConst ``replay_sound)
      #[mkRawNatLit m, mkRawNatLit n, initial, a, valid, mkConst last]
  addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := proof })

/-- Each prefixed segment reads an untrusted proposal. The preceding
segment must prove the complete state at exactly this boundary. -/
private def proposal (path : String) : IO Grid := do
  let ls := (← IO.FS.readFile path).splitOn "\n"
  let [x,y,h,t,n,b] := (ls.headD "").splitOn " " | throw (IO.userError "bad header")
  let face := match h with
    | "0" => Side.north
    | "1" => Side.east
    | "2" => Side.south
    | _ => Side.west
  let rows := (ls.drop 1 |>.take n.toNat!).map fun line =>
    (line.splitOn " ").foldl (fun r w => (r <<< 60) + w.toNat!) 0
  let [lo,hi] := (rows.drop b.toNat!).take 2 | throw (IO.userError "missing focus")
  return ⟨x.toNat!,y.toInt!,face,lo,hi,(rows.take b.toNat!).reverse,rows.drop (b.toNat!+2),
          t.toNat!,true⟩

elab "#delta_part " id:ident m:num x:num path:str chunk:num n:num : command => do
  let s ← if path.getString == "" then pure (start x.getNat) else liftM (proposal path.getString)
  liftCoreM <| proveSegment id.getId m.getNat chunk.getNat n.getNat s


private def extend (name prior : Name) (chunk n : Nat) : CoreM Unit := do
  let eq := (← getConstInfo prior).type
  unless eq.isAppOfArity ``Eq 3 do throwError "expected an equality"
  let lhs := eq.getAppArgs[1]!
  unless lhs.isAppOfArity ``KernelMachine.iterate 3 do throwError "expected an iteration"
  let args := lhs.getAppArgs
  let m ← numeral args[0]!
  let i ← numeral args[1]!
  let a := args[2]!
  let b := eq.appArg!
  let (z,cache) ← restore b
  let stepName := name ++ Name.mkSimple "_tail"
  proveSegment stepName m chunk n z (some (b,cache)) true
  let c := (← getConstInfo stepName).type.appArg!
  let lhs' := mkApp3 (mkConst ``KernelMachine.iterate) args[0]! (mkRawNatLit (i+n)) a
  let eq' := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Grid) lhs' c
  let pf := mkAppN (mkConst ``KernelMachine.chain)
      #[args[0]!, args[1]!, mkRawNatLit n, a, b, c, mkConst prior, mkConst stepName]
  addDecl (.thmDecl { name := name, levelParams := [], type := eq', value := pf })

/-- Start an extendible replay from blank. -/
elab "#chain_start " id:ident m:num x:num chunk:num n:num : command =>
  liftCoreM <| proveSegment id.getId m.getNat chunk.getNat n.getNat (start x.getNat) none true

/-- Extend a checked replay by n more steps. The theorem starts at the
original blank grid. No checkpoint file or external generator is needed. -/
elab "#chain_next " id:ident prior:ident chunk:num n:num : command =>
  liftCoreM <| extend id.getId prior.getId chunk.getNat n.getNat


end TurmiteLean.Highways.SingleRight.KernelMachine.Fast.Zip.Delta

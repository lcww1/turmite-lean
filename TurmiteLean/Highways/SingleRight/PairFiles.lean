import TurmiteLean.Highways.SingleRight.PairChunks

/-! Independently checkable interval segments. Two untrusted input files
supply candidate endpoint states at a boundary. The very first state
is always the blank pair. Full equality at every join is checked by Lean. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

open Lean Elab Command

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

elab "#interval_files " id:ident lo:num hi:num a:str b:str chunk:num n:num : command => do
  let low ← liftM (proposal a.getString)
  let high ← liftM (proposal b.getString)
  liftCoreM <| proveSegment id.getId lo.getNat hi.getNat chunk.getNat n.getNat ⟨low,high,true⟩

/-- Get the iteration and the endpoint from an ordinary segment equality. -/
private def readPart (id : Name) : CoreM (Array Expr × Expr) := do
  let eq := (← getConstInfo id).type
  unless eq.isAppOfArity ``Eq 3 && eq.getAppArgs[1]!.isAppOfArity ``many 4 do
    throwError "expected an interval replay at {id}"
  return (eq.getAppArgs[1]!.getAppArgs,eq.appArg!)

elab "#join_intervals " id:ident stem:ident count:num : command => do
  let n := count.getNat
  unless n ≥ 2 do throwError "two or more segments required"
  let part (i : Nat) := Name.mkSimple (stem.getId.toString ++ toString i)
  liftCoreM do
    let (a,end₀) ← readPart (part 0)
    let some size := a[2]!.rawNatLit? | throwError "expected a literal size"
    let mut total := size
    let mut last := end₀
    let mut prev := part 0
    for i in [1:n] do
      let (b,nextEnd) ← readPart (part i)
      let some k := b[2]!.rawNatLit? | throwError "expected a literal size"
      let name := if i+1 == n then id.getId else id.getId ++ Name.mkSimple s!"_join{i}"
      let lhs := mkApp4 (mkConst ``many) a[0]! a[1]! (mkRawNatLit (total+k)) a[3]!
      let eq := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Pair) lhs nextEnd
      let proof := mkAppN (mkConst ``chain) #[a[0]!,a[1]!,mkRawNatLit total,b[2]!,
        a[3]!,last,nextEnd,mkConst prev,mkConst (part i)]
      addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := proof })
      prev := name
      total := total+k
      last := nextEnd

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval

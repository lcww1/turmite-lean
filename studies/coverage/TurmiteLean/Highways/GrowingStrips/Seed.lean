import Lean
import TurmiteLean.Highways.GrowingStrips.Program

/-! Build small closed kernel obligations for a long blank-start transient.
The computed intermediate boards are proposed witnesses. Each chunk proves
the stated endpoint by kernel reduction before the chunk proofs are composed. -/
namespace TurmiteLean.Highways.GrowingStrips
open Lean Elab Command SweepTape

private def sideSyntax : Side → CommandElabM (TSyntax `term)
  | .north => `(term| Side.north)
  | .east => `(term| Side.east)
  | .south => `(term| Side.south)
  | .west => `(term| Side.west)

private def tapeSyntax (t : Tape) : CommandElabM (TSyntax `term) := do
  let d ← sideSyntax t.dir
  `(term| (⟨$(quote t.west),$(quote t.here),$(quote t.east),$(quote t.row),$d⟩ : Tape))

syntax "certify_seed " str num num num num num num num " using " ident &" as " ident ident : command

elab_rules : command
  | `(certify_seed $lit:str $bound:num $rotation:num $left:num $right:num $bottom:num $height:num $time:num
      using $opening:ident as $endName:ident $proofName:ident) => do
    let letters ← lit.getString.toList.mapM fun c => match c with
      | 'L' => pure Rotor.left | 'R' => pure Rotor.right | _ => throwError "expected L/R word"
    if h : letters≠[] then
      let w := prefixOf ⟨letters,h⟩ bound.getNat
      let front ← match rotation.getNat with
        | 0 => pure Side.north | 1 => pure Side.east | 2 => pure Side.south | 3 => pure Side.west
        | _ => throwError "invalid frontier"
      let frontTerm ← sideSyntax front
      let start := initial front left.getNat right.getNat bottom.getNat
      let startTerm ← `(term| initial $frontTerm $left $right $bottom)
      let roof := height.getNat+bottom.getNat
      let mut board := start
      let mut boardTerm := startTerm
      let mut prev : TSyntax `term ← `(term| (rfl : replay $opening $(quote roof) 0 $startTerm=some $startTerm))
      let mut t := 0
      for i in [: (time.getNat+4095)/4096] do
        let len := min 4096 (time.getNat-t)
        let some after := replay w roof len board | throwError "seed rejected at chunk {i} near step {t}"
        let last := t+len == time.getNat
        let q := if last then endName else mkIdent (Name.mkSimple s!"seedBoard{i}")
        let k := mkIdent (Name.mkSimple s!"seedChunk{i}")
        let combined := if last then proofName else mkIdent (Name.mkSimple s!"seedPrefix{i}")
        let out ← tapeSyntax after
        if last then elabCommand (← `(def $q : Tape := $out))
        else elabCommand (← `(private def $q : Tape := $out))
        elabCommand (← `(private theorem $k :
          replay $opening $(quote roof) $(quote len) $boardTerm=some $q := by decide +kernel))
        let term ← `(term| @replay_add $opening $(quote roof) $(quote t) $(quote len)
          $startTerm $boardTerm $q $prev $k)
        let statement ← `(term| replay $opening $(quote roof) $(quote (t+len)) $startTerm=some $q)
        if last then elabCommand (← `(theorem $combined : $statement := $term))
        else elabCommand (← `(private theorem $combined : $statement := $term))
        prev := combined
        boardTerm := q
        t := t+len
        board := after
      if t==0 then throwError "a zero-length transient uses the initial tape directly"
    else throwError "empty rule"

end TurmiteLean.Highways.GrowingStrips

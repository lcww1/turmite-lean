import Lean.Elab.Term
import TurmiteLean.Parity.OlderSquare
import TurmiteLean.Parity.SurvivalExample

/-! Check the draws and the dual covers from the tape audit on
each active line. The reader groups offers by event and checks line
identity, phase constraints and the per-site visit counts. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Evidence

-- Each event carries q, the sites with their visit counts, and two
-- full choices. Covers are shared by all events on one line.
private abbrev Row := Nat × List (Cell × Nat) × List Cell × List Cell
private abbrev Block := List Row × List Cell × List Cell

open Lean Elab Term in
elab "olderChoices% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing offers"
  unless head == "area,piece,axis,coordinate,inward,demand,opening,contact,x,y,reads,occurrence,added,reentries,clock,seen,chosen,cover,light_chosen,light_cover" do
    throwError "bad offer header"
  let mut blocks : List (Nat × Block) := []
  let mut seen : Std.HashMap (Nat × Cell) (Nat × Nat × Nat) := {}
  let mut line : List Row := []
  let mut C : List Cell := []
  let mut D : List Cell := []
  let mut sites : List (Cell × Nat) := []
  let mut picks : List Cell := []
  let mut small : List Cell := []
  let mut last : Nat × String × Int := (0,"",0)
  let mut q := 0
  let mut need := 0
  let mut tick := 0
  let mut n := 0
  for row in rows do
    let [m,i,axis,z,b,v,a,u,x,y,l,j,_,g,_,_,r,c,s,d] := row.splitOn ","
      | throwError "bad offer row"
    let some [area,piece,back,gain,op,contact,reads,load,returns] :=
      [m,i,b,v,a,u,l,j,g].mapM String.toNat? | throwError "bad count"
    let some [coord,h,k] := [z,x,y].mapM String.toInt? | throwError "bad site"
    let key := (area,axis,coord)
    let site := (h,k)
    let (prior,visits,total) := seen.getD (area,site) (0,reads,returns)
    unless op < contact && contact < piece && (piece-op)%2 == 1 &&
        load == prior+1 && 2*load ≤ reads && load ≤ returns && visits == reads && total == returns &&
        ((axis == "x" && coord == h && (h+k)%2 == 0) ||
         (axis == "y" && coord == k && (h+k)%2 == 1 && k != -1)) do
      throwError "bad site history at {area} {piece}"
    seen := seen.insert (area,site) (load,reads,returns)
    if last != key || tick != piece then
      if !sites.isEmpty then
        unless q + need == sites.length do throwError "bad demand"
        line := (q,sites,picks,small) :: line
        sites := []; picks := []; small := []
      if last != key && !line.isEmpty then
        unless last.1 < area || last.1 == area &&
          (last.2.1 < axis || last.2.1 == axis && last.2.2 < coord) do
          throwError "unsorted lines"
        blocks := (last.1,line,C,D) :: blocks
        line := []; C := []; D := []
      unless last != key || tick < piece do throwError "piece out of order"
      last := key; tick := piece; q := back; need := gain
    unless q == back && need == gain && need > 0 do throwError "inconsistent record"
    sites := (site,reads) :: sites
    if r == "1" then picks := site :: picks
    if s == "1" then small := site :: small
    if c == "1" && !C.contains site then C := site :: C
    if d == "1" && !D.contains site then D := site :: D
    n := n + 1
  unless q + need == sites.length && n == 6300 do throwError "incomplete offer data"
  line := (q,sites,picks,small) :: line
  blocks := (last.1,line,C,D) :: blocks
  return toExpr blocks.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

private noncomputable def data : List (Nat × Block) :=
  olderChoices% (include_str "../../docs/llrr_lap_range_evidence/older_offers.csv")

private def claims (light : Bool) (b : Block) :=
  b.1.map fun (q,sites,_,_) =>
    let demand := sites.length - q
    let allowed := (sites.filter fun (s : Cell × Nat) => !light || s.2 ≤ 32).map Prod.fst
    (⟨allowed,allowed.length - demand⟩ : Offer)

private def choices (light : Bool) (b : Block) :=
  b.1.map fun (_,_,cs,ds) => if light then ds else cs

private def cover (light : Bool) (b : Block) := if light then b.2.2 else b.2.1

private def score (light : Bool) (b : Block) := (choices light b).flatten.eraseDups.length

private def valid (light : Bool) (b : Block) :=
  certificate (claims light b) (choices light b) (cover light b) (score light b)

theorem verified :
    data.length = 477 ∧ data.all (fun z => valid false z.2 && valid true z.2) = true := by
  constructor <;> decide +kernel

theorem maxima (z : Nat × Block) (mem : z ∈ data) (light : Bool) :
    Best (claims light z.2) (score light z.2) := by
  have ok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp verified.2 z mem)
  apply optimal _ (choices light z.2) (cover light z.2)
  cases light
  · exact ok.1
  · exact ok.2

private def totals (bs : List Block) :=
  ((bs.map fun b => value (claims false b)).sum,
   (bs.map fun b => score false b).sum,
   (bs.map fun b => value (claims true b)).sum,
   (bs.map fun b => score true b).sum)

private noncomputable def atArea (area : Nat) :=
  totals ((data.filter fun z => z.1 == area).map Prod.snd)

-- In order: total V, maximum distinct, light units, maximum distinct light.
theorem four_gaps :
    atArea 368482 = (405,378,217,217) ∧
    atArea 1434966 = (681,672,394,391) ∧
    atArea 1802580 = (1053,1048,359,357) ∧
    atArea 2538664 = (1171,1155,404,403) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Evidence

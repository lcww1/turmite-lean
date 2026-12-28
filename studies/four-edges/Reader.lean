import Verify

/- Offline evaluator for a proposed ring at entry. It rebuilds the entire
reference lap, then runs the Boolean checker proved sound in Verify.lean. -/
namespace TurmiteLean.Highways.Islands.Edge
open StripMotion (Pose)

structure Ring where
  l : Int
  r : Int
  b : Int
  u : Int
  width : Nat

def Ring.bytes (s : Ring) :=
  2*s.width*((s.r-s.l+1).toNat+(s.u-s.b+1).toNat-2*s.width)

def Ring.index (s : Ring) (p : Cell) : Nat :=
  let x := p.1
  let y := p.2
  let i := x-s.l
  let j := y-s.b
  let w := s.r-s.l+1
  let h := s.u-s.b+1
  let k : Int := s.width
  if i<0 || w≤i || j<0 || h≤j then s.bytes
  else if j < k then (j*w+i).toNat
  else if h-k ≤ j then ((s.bytes:Int)-(h-j)*w+i).toNat
  else if i<k then (k*w+(j-k)*2*k+i).toNat
  else if w-k ≤ i then (k*w+(j-k)*2*k+i-w+2*k).toNat
  else s.bytes

def Ring.read (s : Ring) (data : ByteArray) (p : Cell) :=
  let i := s.index p
  if h : i < data.size then data[i].toNat else 0

/-- The replay is a producer of observations. Untrusted computed values
are used solely as inputs to the independent finite test. -/
def rebuild (f : Lap) (s : Ring) (first : Pose) (data : ByteArray) : Option Trace := Id.run do
  if data.size != s.bytes then return none
  let mut cur := first
  let mut board := data
  let mut path : Array Pose := #[]
  for _ in [:f.stop-f.start] do
    path := path.push cur
    let i := s.index cur.loc
    if i≥board.size then return none
    let a := board[i]!.toNat
    if a≥16 then return none
    let r := move a cur.dir
    board := board.set! i (UInt8.ofNat r.1)
    cur := ⟨StripMotion.add cur.loc r.2,r.2⟩
  path := path.push cur
  return some ⟨fun t => path[t-f.start]?.getD first,s.read data,s.read board⟩

def evaluateFile (path : String) (f : Lap) (s : Ring) (first : Pose) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let some v := rebuild f s first data | throw (IO.userError "Ring size, symbol or coverage error")
  IO.println s!"Replayed {f.stop-f.start} moves from {f.start}."
  IO.println s!"Half-lap at {f.half} hits {repr (v.atTime f.half)}"
  IO.println s!"Lap ends at {f.stop} with {repr (v.atTime f.stop)}"
  let pass := f.check v
  IO.println s!"Lap.check = {pass}"
  unless pass do throw (IO.userError "The finite circuit test failed")
end TurmiteLean.Highways.Islands.Edge

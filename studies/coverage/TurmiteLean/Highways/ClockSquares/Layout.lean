import TurmiteLean.Highways.SquareCircuit.Residues
import TurmiteLean.Highways.SquareAtlas.SharedPath
import TurmiteLean.Highways.SquareCaptures.Replay

/-! Seed counts on cells a later lap can reach. The initial group supplies a
chronological count ledger on those cells. Its poses do not prescribe the
transient. Each candidate reaches the entrance through its own blank replay. -/
namespace TurmiteLean.Highways.ClockSquares
open PrefixCertificate SquareCircuit SquareAtlas SquareCaptures
attribute [local instance] lexOrd

structure Layout where
  initial : Group
  early : List Segment
  late : List Segment
  north : Anchor
  south : Anchor
  linear : Nat
  southOffset : Nat
  ignored : List Cell

def Layout.regular (l : Layout) := l.early.map Segment.group ++ l.late.map Segment.group
def Layout.plan (l : Layout) := l.initial :: l.regular
def Layout.startEvents (l : Layout) := layer l.plan 0
def Layout.count (l : Layout) (z : Cell) := (readsAt l.startEvents z).length
def Layout.elapsed (l : Layout) (n : Nat) := l.linear*n+64*n*n
def Layout.path (l : Layout) (n : Nat) := later l.early l.late n

def Layout.geometry (l : Layout) : Prop :=
  l.initial.mode=.seed ∧ l.north.drift=(-2,2) ∧ l.south.drift=(2,-2) ∧ 0<l.linear ∧
  fixedCost l.early=l.southOffset ∧ growthCost l.early=32 ∧
  fixedCost l.early+fixedCost l.late=l.linear+64 ∧ growthCost l.early+growthCost l.late=128 ∧
  l.ignored.all (fun z => (lanes l.regular).all (fun a => (a.lookup (grid z)).isNone))=true

instance (l : Layout) : Decidable l.geometry := by unfold Layout.geometry; infer_instance

structure Layout.Valid (l : Layout) : Prop where
  geometry : l.geometry
  ordered : Ordered l.plan
  ledgers : ∀ z, Good (book (lanes l.plan) (grid z)) 5

structure Entry where
  literal : Word
  cap : Nat
  start : Nat

def Entry.opening (d : Entry) := GrowingStrips.prefixOf d.literal (d.cap-1)

def compatible (l : Layout) (d : Entry) : Prop :=
  segmentsOK d.opening l.early l.north l.south=true ∧
  segmentsOK d.opening l.late l.south l.north.next=true

instance (l : Layout) (d : Entry) : Decidable (compatible l d) := by unfold compatible; infer_instance

def fieldsOK (l : Layout) (s : Snapshot) : Bool :=
  (s.board.toList.map Prod.fst ++ l.startEvents.map (fun e => e.pose.cell)).all
    (fun z => decide (z∈l.ignored) || s.count z==l.count z)

def ready (l : Layout) (d : Entry) : Bool :=
  let s := replay d.opening d.start
  decide (compatible l d) && decide (5≤d.cap) && decide (s.peak=d.cap) &&
  decide (s.cell=l.north.base.cell) && decide (s.heading=l.north.base.dir) && fieldsOK l s

theorem fields_sound {l : Layout} {s : Snapshot} (ok : fieldsOK l s=true) {z : Cell} (hz : z∉l.ignored) :
    s.count z=l.count z := by
  have atKey (h : z∈s.board.toList.map Prod.fst ++ l.startEvents.map (fun e => e.pose.cell)) :=
    List.all_eq_true.mp ok z h
  by_cases active : z∈l.startEvents.map (fun e => e.pose.cell)
  · simpa [hz] using atKey (List.mem_append_right _ active)
  cases h : s.board[z]? with
  | some v =>
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
    simpa [hz] using atKey (List.mem_append_left _ (List.mem_map.mpr ⟨(z,v),mem,rfl⟩))
  | none =>
    have empty : l.startEvents.filter (fun e => e.pose.cell==z)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨mem,eqn⟩ := List.mem_filter.mp he
      exact active (List.mem_map.mpr ⟨e,mem,beq_iff_eq.mp eqn⟩)
    simp [Snapshot.count,h,Layout.count,readsAt,empty]

end TurmiteLean.Highways.ClockSquares

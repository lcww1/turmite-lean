import TurmiteLean.Highways.SquareCircuit.History

/-! Space and time addresses for affine copies of a fixed list of departures.
One unit on a diagonal chart is four units of x+y or x-y. -/
namespace TurmiteLean.Highways.SquareCircuit

inductive Trend | fixed | up | down deriving DecidableEq, Repr
inductive Mode
  | seed
  | ray (alongU positive : Bool)
  | sheet (copyU positiveU positiveV : Bool)
  deriving DecidableEq, Repr

def trend (positive : Bool) := if positive then Trend.up else .down

def Mode.axes : Mode → Trend × Trend
  | .seed => (.fixed,.fixed)
  | .ray true s => (trend s,.fixed)
  | .ray false s => (.fixed,trend s)
  | .sheet _ s t => (trend s,trend t)

def Mode.base : Mode → Nat | .seed => 0 | .ray .. => 1 | .sheet .. => 2

def Mode.selector : Mode → Nat | .sheet true .. => 1 | .sheet false .. => 2 | _ => 0

def Mode.copies : Mode → Nat → Nat
  | .seed,l => if l=0 then 1 else 0
  | .ray ..,l => if 0<l then 1 else 0
  | .sheet ..,l => l-1

def Mode.params (m : Mode) (l k : Nat) : Nat × Nat :=
  match m with
  | .seed => (0,0)
  | .ray true _ => (l-1,0)
  | .ray false _ => (0,l-1)
  | .sheet true .. => (k,l-2-k)
  | .sheet false .. => (l-2-k,k)

def choose (sel : Nat) (u v : Nat) := if sel=1 then u else if sel=2 then v else 0

def Mode.stage (m : Mode) (u v : Nat) := m.base+u+v

theorem params_valid {m : Mode} {l k : Nat} (ok : k<m.copies l) :
    let (u,v) := m.params l k
    m.stage u v=l ∧ choose m.selector u v=k ∧
      (m.axes.1=.fixed → u=0) ∧ (m.axes.2=.fixed → v=0) := by
  cases m with
  | seed => cases l <;> simp_all [Mode.copies,Mode.params,Mode.stage,Mode.base,Mode.axes,Mode.selector,choose]
  | ray b s => cases b <;> cases s <;> cases l <;>
      simp_all [Mode.copies,Mode.params,Mode.stage,Mode.base,Mode.axes,Mode.selector,choose,trend] <;> omega
  | sheet b s t => cases b <;> cases s <;> cases t <;>
      simp_all [Mode.copies,Mode.params,Mode.stage,Mode.base,Mode.axes,Mode.selector,choose,trend] <;> omega

theorem params_of_axes (m : Mode) (u v : Nat) (xu : m.axes.1=.fixed → u=0) (xv : m.axes.2=.fixed → v=0) :
    let l := m.stage u v
    let k := choose m.selector u v
    k<m.copies l ∧ m.params l k=(u,v) := by
  cases m with
  | seed => simp [Mode.axes] at xu xv; subst u; subst v; decide
  | ray b s => cases b <;> cases s <;> simp_all [Mode.axes,trend,Mode.params,Mode.copies,
      Mode.stage,Mode.base,Mode.selector,choose,show 0<1+u by omega,show 0<1+v by omega]
  | sheet b s t => cases b <;> simp [Mode.params,Mode.copies,Mode.stage,Mode.base,Mode.selector,choose] <;> omega

def Trend.disp : Trend → Nat → Int | .fixed,_ => 0 | .up,k => k | .down,k => -(k:Int)

def Trend.offset : Trend → Int → Int → Option Nat
  | .fixed,b,q => if b=q then some 0 else none
  | .up,b,q => if b≤q then some (q-b).toNat else none
  | .down,b,q => if q≤b then some (b-q).toNat else none

private theorem recover (d : Trend) (b : Int) (k : Nat) (fixed : d=.fixed → k=0) :
    d.offset b (b+d.disp k)=some k := by
  cases d <;> simp_all [Trend.offset,Trend.disp,show b≤b+(k:Int) by omega,show b+ -(k:Int) ≤ b by omega] <;> omega

private theorem locate_axis {d : Trend} {b q : Int} {k : Nat} (eq : d.offset b q=some k) :
    q=b+d.disp k ∧ (d=.fixed → k=0) := by
  cases d <;> simp only [Trend.offset,Trend.disp] at * <;> split at eq <;> simp_all <;> omega

structure Grid where
  u : Int
  v : Int
  ru : Int
  rv : Int
  deriving DecidableEq, Repr

def grid (c : Cell) : Grid :=
  let u := c.1+c.2
  let v := c.1-c.2
  ⟨u/4,v/4,u%4,v%4⟩

theorem grid_inj {c d : Cell} (h : grid c=grid d) : c=d := by
  obtain ⟨x,y⟩ := c; obtain ⟨a,b⟩ := d
  simp [grid,Grid.mk.injEq] at h
  apply Prod.ext <;> dsimp <;> omega

def Mode.delta (m : Mode) (u v : Nat) : Cell :=
  let a := m.axes.1.disp u
  let b := m.axes.2.disp v
  (2*(a+b),2*(a-b))

def moved (p : Pose) (d : Cell) : Pose := ⟨(p.cell.1+d.1,p.cell.2+d.2),p.dir⟩

theorem grid_moved (p : Pose) (m : Mode) (u v : Nat) :
    grid (moved p (m.delta u v)).cell =
      {grid p.cell with u := (grid p.cell).u+m.axes.1.disp u, v := (grid p.cell).v+m.axes.2.disp v} := by
  simp only [grid,moved,Mode.delta]
  congr 1 <;> omega

structure Atom where
  tick : Nat
  pose : Pose
  old : Nat
  deriving DecidableEq, Repr

structure Group where
  number : Nat
  mode : Mode
  atoms : List Atom
  deriving Repr

structure Lane where
  number : Nat
  mode : Mode
  atom : Atom
  deriving Repr

def Lane.tag (a : Lane) := 3*a.number+a.mode.selector

def Lane.mark (a : Lane) (u v : Nat) : Mark :=
  ⟨⟨a.mode.stage u v,a.tag,choose a.mode.selector u v,a.atom.tick⟩,a.atom.old⟩

def Lane.event (a : Lane) (l k : Nat) : Event :=
  let (u,v) := a.mode.params l k
  ⟨moved a.atom.pose (a.mode.delta u v),a.mark u v⟩

def Lane.lookup (a : Lane) (q : Grid) : Option Mark := do
  let b := grid a.atom.pose.cell
  if q.ru != b.ru || q.rv != b.rv then none else
    let u ← a.mode.axes.1.offset b.u q.u
    let v ← a.mode.axes.2.offset b.v q.v
    return a.mark u v

theorem lookup_event (a : Lane) (l k : Nat) (ok : k<a.mode.copies l) :
    a.lookup (grid (a.event l k).pose.cell)=some (a.event l k).mark ∧
    (a.event l k).mark.key=⟨l,a.tag,k,a.atom.tick⟩ := by
  cases hp : a.mode.params l k with | mk u v =>
   have valid := params_valid ok
   rw [hp] at valid
   obtain ⟨hl,hk,hu,hv⟩ := valid
   simp [Lane.event,hp,Lane.lookup,grid_moved,recover _ _ _ hu,recover _ _ _ hv,Lane.mark,hl,hk]

theorem lookup_complete {a : Lane} {z : Cell} {m : Mark} (eq : a.lookup (grid z)=some m) :
    ∃ l k, k<a.mode.copies l ∧ (a.event l k).pose.cell=z ∧ (a.event l k).mark=m ∧ m.key.stage=l := by
  dsimp only [Lane.lookup] at eq
  split at eq
  · contradiction
  · rename_i residues
    simp at residues
    cases hu : a.mode.axes.1.offset (grid a.atom.pose.cell).u (grid z).u with
    | none => simp [hu] at eq
    | some u =>
      cases hv : a.mode.axes.2.offset (grid a.atom.pose.cell).v (grid z).v with
      | none => simp [hu,hv] at eq
      | some v =>
        simp [hu,hv] at eq
        subst m
        obtain ⟨du,zu⟩ := locate_axis hu
        obtain ⟨dv,zv⟩ := locate_axis hv
        obtain ⟨ok,hp⟩ := params_of_axes a.mode u v zu zv
        refine ⟨_,_,ok,?_,?_,rfl⟩
        · apply grid_inj
          simp only [Lane.event,hp,grid_moved]
          cases g : grid z; simp_all
        · simp [Lane.event,hp]

end TurmiteLean.Highways.SquareCircuit

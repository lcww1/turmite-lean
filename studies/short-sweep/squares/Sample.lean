import Density

/-!
# Finite-time sampling inside a repeated strip

A partial strip is a number of complete passages followed by one shorter
passage. Count the terminal position once, whether or not it is new.
-/
namespace StripMotion
open StripGeometry

structure Sample (w : Word) (t area : Nat) (h : Pose) (old : Nat) : Prop where
  visited : HasSize (Territory w t) area
  head : (run w.physical blankWalk t).head=h
  read : (run w.physical blankWalk t).tape h.loc=old

structure Reading (p : Plan) (P : Cell → Prop) (v : Table)
    (d : Corner) (s : State Nat) (j elapsed freshCount : Nat)
    (pose : Pose) (old : Nat) : Prop where
  check : ∀ u, (∀ z,P z → p.Exterior 0 z) → Aligned p P j j d s u →
    fresh (raw v) u (elapsed+1) = freshCount ∧
    (run (raw v) u elapsed).head=pose ∧ (run (raw v) u elapsed).tape pose.loc=old

theorem Band.probe (b : Band) {v : Table} (compatible : ∀ i,i≤b.high → v i=b.v i)
    {q : Section} {s t z : Packed} {n k j i r g : Nat} (ok : b.segment q s t n)
    (count : Packed.bumpCount b.frame b.v n s = k)
    (copy : i≤q.extra j j) (part : r<n)
    (target : Packed.replay b.frame b.v b.high (b.valid q) r s = some z)
    (cost : Packed.bumpCount b.frame b.v r s = g) :
    Reading b.plan b.P v q.first (Packed.inflate b.frame s) j (i*n+r) (i*k+(g+charge (Packed.inflate b.frame z)))
      (z.head.shift (q.delta b.plan j j i)) (b.frame.decode z.code z.head.loc) := by
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨e,pass⟩ := Packed.sound b.low compatible ok.1
  have paid := (Packed.count_ok b.low compatible ok.1).trans count
  have sub : ∀y,b.valid q y=true → b.P y :=
    fun _ hz => (Bool.and_eq_true _ _ |>.mp hz).1
  have foot : ∀y,b.valid q y=true → q.Foot b.plan y :=
    fun _ hz => of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hz).2
  let a := Packed.inflate b.frame s
  have join : q.Join b.plan a.head (run (raw v) a n).head := by
    unfold a
    rw [e]
    exact ok.2
  constructor
  intro u out align
  let cp:=Section.copies foot j j
  have start : u.head=a.head.shift (cp.offset 0) := by
    change u.head=a.head.shift (q.delta b.plan j j 0)
    rw [q.start_delta]
    exact align.1
  have glue : ∀ h,h<cp.last →
      (run (raw v) a n).head.shift (cp.offset h)=a.head.shift (cp.offset (h+1)) :=
    fun _ hi => Section.joined join hi
  have bound : i≤cp.last := copy
  obtain ⟨done,head,_⟩ := cp.prefix_copies (raw v) a u n out sub pass align.2
    start glue i (by omega)
  have sync := cp.aligned (raw v) a u n sub bound done head
  have reach := (Packed.sound b.low compatible target).1
  have visited := pass r part
  have stop := sync.move (n:=r) (w:=raw v) (fun y hy => pass y (by omega))
  unfold a at stop
  rw [reach] at stop visited
  refine ⟨?_,?_,?_⟩
  · have g0 := cp.gain out sub pass align.2 start glue i (by omega)
    rw [paid] at g0
    have terminal := sync.gain (n:=r+1) (w:=raw v) (fun y hy => pass y (by omega))
    have goal := (Packed.count_ok b.low compatible target)
    rw [Nat.add_assoc,fresh_append,g0,terminal]
    unfold a
    rw [fresh_next,goal,reach,cost]
  · rw [run_add]
    exact stop.1
  · rw [run_add]
    exact stop.2 _ visited

namespace Certificate
variable {w : Word} {p : Plan} (f : Certificate p (raw w.cyclic)) {T d : Nat}

theorem sample (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    {z : State Nat} {c : Corner} {time gain : Duration}
    (first : Tallied p f.P (raw w.cyclic) f.corner f.entrance c z time gain)
    {j prior elapsed count old t area value : Nat} {pose h : Pose}
    (init : fresh (raw w.cyclic) blankWalk (T+ticks d j) = prior)
    (part : Reading p f.P w.cyclic c z j elapsed count pose old)
    (clock : T+ticks d j+(time j j+elapsed)=t)
    (size : prior+(gain j j+count)=area)
    (whereAt : pose=h)
    (cell : old%w.length=value) :
    Sample w t area h value := by
  subst t area h value
  have ready := f.iterate 0 0 _ (f.original hit.outside) j
  simp only [Nat.zero_add,f.clocks hd law] at ready
  have arrived := (first.checked.transport f.outside ready.1).1
  obtain ⟨charge,loc,read⟩ := part.check _ f.outside arrived
  have location := w.run_project blankWalk (T+ticks d j+(time j j+elapsed))
  rw [project_blankWalk,run_add,run_add,run_add,hit.approach] at location
  constructor
  · have a : Area w (T+ticks d j+(time j j+elapsed))=prior+(gain j j+count) := by
      unfold Area
      rw [Nat.add_assoc _ _ 1,Nat.add_assoc _ elapsed 1,fresh_append,init,run_add,hit.approach,
        fresh_append,first.cost _ _ _ f.outside ready.1,charge]
    rw [←a]
    exact area_cardinality _ _
  · rw [←location]
    exact loc
  · rw [←location]
    unfold Word.project
    dsimp
    rw [read]

end Certificate
end StripMotion
#print axioms StripMotion.Certificate.sample

import Rows
import Frontiers

/-!
# From a literal blank field to infinitely many enlarged blocks

The finite checks use unwrapped departure counts. Projection to the
physical colour palette commutes with the individual-step dynamics.
-/
namespace StripMotion
open StripGeometry

def blankWalk : State Nat := ⟨⟨(0,0),(0,1)⟩,fun _ => 0⟩
def pathOf (w : Word) (t : Nat) := (run w.physical blankWalk t).head.loc

theorem project_blankWalk (w : Word) : w.project blankWalk = blankWalk := by
  simp [Word.project,blankWalk]

theorem unpack_blankWalk (c : Panel) : Packed.inflate c ⟨blankWalk.head,0⟩ = blankWalk := by
  simp [Packed.inflate,blankWalk]
  funext z
  simp [Panel.decode,Panel.digit]

structure begins (c : Panel) (w : Word) (s t : Packed) (n : Nat) : Prop where
  eq : run (raw w.cyclic) (Packed.inflate c s) n = Packed.inflate c t

theorem begins.checked {c : Panel} {w : Word} {s t : Packed} {n : Nat}
    (ok : Packed.replay c w.cyclic 254 (fun _ => true) n s=some t) :
    begins c w s t n :=
  ⟨(Packed.sound (by decide) (fun _ _ => rfl) ok).1⟩

theorem begins.join {c : Panel} {w : Word} {s t u : Packed} {n m : Nat}
    (a : begins c w s t n) (b : begins c w t u m) :
    begins c w s u (n+m) := by
  constructor
  rw [run_add,a.eq,b.eq]

structure BlankStart (c : Panel) (w : Word) (t : Packed) (n : Nat) : Prop where
  eq : run (raw w.cyclic) blankWalk n = Packed.inflate c t

theorem begins.from_blank {c : Panel} {w : Word} {t : Packed} {n : Nat}
    (h : begins c w ⟨blankWalk.head,0⟩ t n) : BlankStart c w t n := by
  constructor
  have q := h.eq
  rw [unpack_blankWalk] at q
  exact q

namespace Certificate
variable {w : Word} {p : Plan} (f : Certificate p (raw w.cyclic))

structure Arrived (T : Nat) : Prop where
  approach : run (raw w.cyclic) blankWalk T = f.entrance
  outside : ∀ y,p.Exterior f.margin y → f.entrance.tape y = f.blank

theorem follow {T : Nat} (hit : f.Arrived T) (t : Nat) :
    (run w.physical blankWalk (T+t)).head = (run (raw w.cyclic) f.entrance t).head := by
  have q := w.run_project blankWalk (T+t)
  rw [project_blankWalk,run_add,hit.approach] at q
  rw [←q]
  rfl

theorem far {T : Nat} (hit : f.Arrived T) (opp : f.Opposite) :
    Frontiers (pathOf w) ∧ Escapes (pathOf w) := by
  have ready := f.original hit.outside
  constructor
  · intro m
    obtain ⟨i,j,e⟩ := opp.frontiers ready m
    refine ⟨T+i,T+j,?_⟩
    unfold pathOf
    rw [f.follow hit,f.follow hit]
    exact e
  · intro m
    obtain ⟨t,e⟩ := f.escaped ready m
    refine ⟨T+t,?_⟩
    intro j h
    unfold pathOf
    rw [show j=T+(j-T) by omega,f.follow hit]
    exact e _ (by omega)

def ticks (d j : Nat) := (d-128)*j + 128*j*j

theorem ticks_next {d : Nat} (hd : 128≤d) (j : Nat) :
    ticks d (j+1) = ticks d j + (d+128*(j+j)) := by
  unfold ticks
  have h : d-128+128=d := by omega
  grind

theorem clocks {d : Nat} (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    (j : Nat) : f.clock 0 0 j=ticks d j := by
  induction j with
  | zero => simp [clock,ticks]
  | succ j ih => simp [clock,ih,law,ticks_next hd]

theorem marker {T d : Nat} (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    {z : State Nat} {u : Corner} {time : Duration}
    (part : Checked p f.P (raw w.cyclic) f.corner f.entrance u z time) (j : Nat) :
    (run w.physical blankWalk (T+(ticks d j+time j j))).head = z.head.shift (u.shift p j j) := by
  have ready := f.iterate 0 0 _ (f.original hit.outside) j
  simp only [Nat.zero_add,f.clocks hd law] at ready
  rw [f.follow hit,run_add]
  exact (part.transport f.outside ready.1).1.1

theorem start_join {T d : Nat} (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b)) (j : Nat) :
    (run w.physical blankWalk (T+ticks d j)).head =
      f.entrance.head.shift (f.corner.shift p j j) := by
  have ready := f.iterate 0 0 _ (f.original hit.outside) j
  simp only [Nat.zero_add,f.clocks hd law] at ready
  rw [f.follow hit]
  exact ready.1.1

end Certificate
end StripMotion

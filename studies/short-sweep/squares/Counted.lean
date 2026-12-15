import Area
/-!
# Exact counts for finite replays and stretched strips

A separate count is sound only together with a successful replay.
The replay checks footprint, raw counter bounds and no overflow.
-/
namespace StripMotion
open StripGeometry

namespace Packed

def bumpCount (c : Panel) (v : Table) : Nat → Packed → Nat
  | 0,_ => 0
  | n+1,s =>
    let z:=s.head.loc
    let i:=c.slot z
    let digit:=Panel.digit s.code i
    let d := turn (v digit) s.head.dir
    (if digit=0 then 1 else 0) + bumpCount c v n ⟨⟨add z d,d⟩,s.code+256^i⟩

theorem count_ok {c : Panel} {v u : Table} {bound : Nat} {accept : Cell → Bool}
    (low : bound<255) (compatible : ∀ n,n≤bound → u n = v n)
    {s t : Packed} {n : Nat} (ok : replay c v bound accept n s=some t) :
    fresh (raw u) (inflate c s) n = bumpCount c v n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    rename_i guard
    simp only [Bool.and_eq_true,decide_eq_true_eq] at guard
    obtain ⟨⟨_,inside⟩,limit⟩:=guard
    have old : c.decode s.code s.head.loc=Panel.digit s.code (c.slot s.head.loc) := by
      simp [Panel.decode,inside]
    have hs : step (raw u) (inflate c s) =
        inflate c ⟨⟨add s.head.loc (turn (v (Panel.digit s.code (c.slot s.head.loc))) s.head.dir),
          turn (v (Panel.digit s.code (c.slot s.head.loc))) s.head.dir⟩,
          s.code+256^c.slot s.head.loc⟩ := by
      simp only [step,inflate,raw,old,compatible _ limit,c.decode_bump s.code inside (by omega)]
    rw [fresh,hs,ih ok,bumpCount]
    simp only [charge,inflate,old]
end Packed

structure Measured (c : Panel) (w : Word) (s t : Packed) (n gain : Nat) : Prop where
  reached : begins c w s t n
  visits : fresh (raw w.cyclic) (Packed.inflate c s) n = gain

namespace Measured
variable {c : Panel} {w : Word} {s t u : Packed} {n m g h : Nat}

theorem checked (ok : Packed.replay c w.cyclic 254 (fun _ => true) n s=some t)
    (count : Packed.bumpCount c w.cyclic n s = g) : Measured c w s t n g :=
  ⟨begins.checked ok,(Packed.count_ok (by decide) (fun _ _ => rfl) ok).trans count⟩

theorem join (a : Measured c w s t n g) (b : Measured c w t u m h) :
    Measured c w s u (n+m) (g+h) := by
  refine ⟨a.reached.join b.reached,?_⟩
  rw [fresh_append,a.visits,a.reached.eq,b.visits]

theorem from_blank (a : Measured c w ⟨blankWalk.head,0⟩ t n g) :
    fresh (raw w.cyclic) blankWalk n = g := by
  have q := a.visits
  rw [unpack_blankWalk] at q
  exact q

end Measured

theorem Band.tally (b : Band) {v : Table} (compatible : ∀ i,i≤b.high → v i=b.v i)
    {q : Section} {s t : Packed} {n k : Nat} (ok : b.segment q s t n)
    (count : Packed.bumpCount b.frame b.v n s = k) :
    Tallied b.plan b.P (raw v) q.first (Packed.inflate b.frame s)
      q.last (Packed.inflate b.frame t) (fun a c => (q.extra a c+1)*n)
      (fun a c => (q.extra a c+1)*k) := by
  refine ⟨b.checked compatible ok,?_⟩
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨e,pass⟩ := Packed.sound b.low compatible ok.1
  have cost := (Packed.count_ok b.low compatible ok.1).trans count
  have sub : ∀z,b.valid q z=true → b.P z :=
    fun _ hz => (Bool.and_eq_true _ _ |>.mp hz).1
  have foot : ∀z,b.valid q z=true → q.Foot b.plan z :=
    fun _ hz => of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hz).2
  let r := Packed.inflate b.frame s
  have join : q.Join b.plan r.head (run (raw v) r n).head := by
    unfold r
    rw [e]
    exact ok.2
  intro a c u out align
  let cp:=Section.copies foot a c
  have start : u.head=r.head.shift (cp.offset 0) := by
    change u.head=r.head.shift (q.delta b.plan a c 0)
    rw [q.start_delta]
    exact align.1
  have glue : ∀ i,i<cp.last →
      (run (raw v) r n).head.shift (cp.offset i)=r.head.shift (cp.offset (i+1)) :=
    fun _ hi => Section.joined join hi
  have g:=cp.gain out sub pass align.2 start glue (cp.last+1) (by omega)
  rw [cost] at g
  exact g

namespace Certificate
variable {w : Word} {p : Plan} (f : Certificate p (raw w.cyclic))
    {T d B g : Nat} {gain : Duration}

theorem block_fresh (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    (init : fresh (raw w.cyclic) blankWalk T = B)
    (lap : Tallied p f.P (raw w.cyclic) f.corner f.entrance f.corner f.exit f.duration gain)
    (gains : ∀ j,gain j j=g+16+32*j) (j : Nat) :
    fresh (raw w.cyclic) blankWalk (T+ticks d j)=B+g*j+16*j*j := by
  induction j with
  | zero => simp [ticks,init]
  | succ j ih =>
    have ready := f.iterate 0 0 _ (f.original hit.outside) j
    simp only [Nat.zero_add,f.clocks hd law] at ready
    rw [ticks_next hd,←Nat.add_assoc,fresh_append,ih,run_add,hit.approach,←law,
        lap.cost _ _ _ f.outside ready.1,gains]
    grind

theorem part_fresh (hit : f.Arrived T)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    {z : State Nat} {u : Corner} {time : Duration}
    (part : Tallied p f.P (raw w.cyclic) f.corner f.entrance u z time gain) (j : Nat) :
    fresh (raw w.cyclic) blankWalk (T+(ticks d j+time j j)) =
      fresh (raw w.cyclic) blankWalk (T+ticks d j) + gain j j := by
  have ready := f.iterate 0 0 _ (f.original hit.outside) j
  simp only [Nat.zero_add,f.clocks hd law] at ready
  rw [←Nat.add_assoc,fresh_append,run_add,hit.approach,part.cost _ _ _ f.outside ready.1]

end Certificate
end StripMotion
#print axioms StripMotion.Certificate.block_fresh
#print axioms StripMotion.Certificate.part_fresh

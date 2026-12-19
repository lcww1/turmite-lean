import TurmiteLean.Highways.SquareCaptures.Future
import TurmiteLean.Highways.SquareCaptures.Replay
import TurmiteLean.Highways.SquareAtlas.Entry

/-! Transferring an expanding square after an independent blank transient.
Only counts on cells which might still be read must agree. -/
namespace TurmiteLean.Highways.SquareCaptures
open SquareCircuit SquareAtlas PrefixCertificate GrowingStrips

structure Basin where
  reference : Entry
  stage : Nat
  ignored : List Cell

def Basin.time (b : Basin) := b.reference.circuit.northTime b.stage

structure Arrival where
  opening : Word
  start : Nat

def ready (b : Basin) (d : Arrival) : Bool :=
  let p := d.opening
  let q := b.reference.circuit.opening
  let a := replay p d.start
  let r := replay q b.time
  decide (5≤p.turns.length) && decide (a.peak=p.turns.length) &&
    decide (a.cell=r.cell) && decide (a.heading=r.heading) &&
    (List.range 5).all (fun j => p.turns[j]?.getD .left==q.turns[j]?.getD .left) &&
    agreeOff a r b.ignored

structure Basin.Valid (b : Basin) : Prop where
  ref : Verified b.reference
  index : b.reference.tailIndex=4
  frozen : sealed b.reference.circuit b.stage b.ignored=true

private theorem paired_step (p q : Word) (a r : Model) (ignored : List Cell)
    (head : a.cell=r.cell) (face : a.heading=r.heading) (cap : a.peak=p.turns.length)
    (away : ∀ z∉ignored, a.count z=r.count z) (read : a.read=r.read)
    (turn : p.turns[r.read]?.getD .left=q.turns[r.read]?.getD .left) (small : r.read<p.turns.length) :
    (a.next p).cell=(r.next q).cell ∧ (a.next p).heading=(r.next q).heading ∧
    (a.next p).peak=p.turns.length ∧ ∀ z∉ignored, (a.next p).count z=(r.next q).count z := by
  simp only [Model.next,read,turn,head,face,cap,true_and]
  refine ⟨by omega,?_⟩
  intro z hz
  simpa [Model.count,List.count_cons] using (away z hz)

private theorem sync {b : Basin} (v : b.Valid) {d : Arrival} (h : ready b d=true) (k : Nat) :
    let p := d.opening
    let q := b.reference.circuit.opening
    let a := sample p (d.start+k)
    let r := sample q (b.time+k)
    a.cell=r.cell ∧ a.heading=r.heading ∧ a.peak=p.turns.length ∧ ∀ z∉b.ignored, a.count z=r.count z := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨minLen,peak⟩,pos⟩,dir⟩,turns⟩,board⟩ := h
  have idx := v.ref.tailOK
  rw [v.index] at idx
  have tail := (tail_reads v.ref.dynamics idx).1
  induction k with
  | zero =>
    obtain ⟨lc,ld,lp,lb⟩ := replay_sound d.opening d.start
    obtain ⟨rc,rd,_,rb⟩ := replay_sound b.reference.circuit.opening b.time
    exact ⟨lc.symm.trans (pos.trans rc),ld.symm.trans (dir.trans rd),lp.symm.trans peak,
      fun z hz => (lb z).symm.trans ((agreeOff_sound board hz).trans (rb z))⟩
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨head,face,cap,agree⟩ := ih
    have late : b.reference.circuit.northTime b.stage≤b.time+k := by unfold Basin.time; omega
    have future := avoids v.ref.dynamics v.frozen late
    have read : (sample d.opening (d.start+k)).read=(sample b.reference.circuit.opening (b.time+k)).read := by
      unfold Model.read; rw [head]; exact agree _ future
    have bound := tail (b.time+k) (by unfold Basin.time Circuit.northTime; omega)
    have rotor := turns _ (show (sample b.reference.circuit.opening (b.time+k)).read<5 from by omega)
    have small : (sample b.reference.circuit.opening (b.time+k)).read<d.opening.turns.length := by omega
    exact paired_step _ _ _ _ _ head face cap agree read rotor small

theorem bounded {b : Basin} (v : b.Valid) {d : Arrival} (ok : ready b d=true) (t : Nat) :
    (sample d.opening t).peak≤d.opening.turns.length := by
  by_cases h : t≤d.start
  · exact Nat.le_trans (sample_peak_mono _ h) (Nat.le_of_eq (sync v ok 0).2.2.1)
  · have eqn := (sync v ok (t-d.start)).2.2.1
    rw [show d.start+(t-d.start)=t by omega] at eqn
    exact Nat.le_of_eq eqn

theorem captured {b : Basin} (v : b.Valid) {d : Arrival} (ok : ready b d=true)
    {w : Word} (a : Agrees d.opening w) (k : Nat) :
    let r := b.reference.circuit.opening
    (orbit w (d.start+k)).cell=(orbit r (b.time+k)).cell ∧
    (orbit w (d.start+k)).heading=(orbit r (b.time+k)).heading := by
  have h := sync v ok k
  have t := visit_bound_transfer d.opening w a (d.start+k) (bounded v ok _) _ (Nat.le_refl _)
  have r := state_law v.ref.dynamics (self_agrees _) (b.time+k)
  exact ⟨t.1.trans (h.1.trans r.1.symm),t.2.1.trans (h.2.1.trans r.2.1.symm)⟩

private theorem late_peak (p : Word) (t j : Nat) (hj : j<(sample p t).peak) :
    ∃ u<t, (sample p u).read=j := by
  induction t with
  | zero => simp [sample] at hj
  | succ t ih =>
    by_cases h : j<(sample p t).peak
    · obtain ⟨u,lt,read⟩ := ih h; exact ⟨u,by omega,read⟩
    · have le : (sample p t).read≤(sample p t).peak := model_count_le_peak ..
      change j<max _ ((sample p t).read+1) at hj
      exact ⟨t,by omega,by omega⟩

theorem recognition {b : Basin} (v : b.Valid) {d : Arrival} (ok : ready b d=true) (w : Word) :
    Agrees d.opening w ↔ ∀ t≤d.start, (orbit w t).cell=(orbit d.opening t).cell := by
  classical
  have probes (i : Fin d.opening.turns.length) : ∃ u<d.start, (sample d.opening u).read=i.val :=
    late_peak _ _ _ (by have e : (sample d.opening d.start).peak=d.opening.turns.length := (sync v ok 0).2.2.1; rw [e]; exact i.isLt)
  exact agrees_iff_trace (self_agrees _) (bounded v ok) d.start (fun i => (probes i).choose)
    (fun i => (probes i).choose_spec) w

theorem four_frontiers_of_capture {b : Basin} (v : b.Valid) {d : Arrival} (ok : ready b d=true)
    {w : Word} (a : Agrees d.opening w) : FourFrontiers (fun t => (orbit w t).cell) := by
  intro after radius
  have h := four_frontiers v.ref.dynamics (self_agrees _) (b.time+after) radius
  have move (P : Cell → Prop) (witness : ∃ t≥b.time+after, P (orbit b.reference.circuit.opening t).cell) :
      ∃ t≥after, P (orbit w t).cell := by
    obtain ⟨t,ht,hp⟩ := witness
    refine ⟨d.start+(t-b.time),by omega,?_⟩
    rw [(captured v ok a _).1,show b.time+(t-b.time)=t by omega]; exact hp
  exact ⟨move (fun z => z.1 < -(radius:Int)) h.1,move (fun z => (radius:Int)<z.1) h.2.1,
    move (fun z => z.2 < -(radius:Int)) h.2.2.1,move (fun z => (radius:Int)<z.2) h.2.2.2⟩

theorem no_highway_of_capture {b : Basin} (v : b.Valid) {d : Arrival} (ok : ready b d=true)
    {w : Word} (a : Agrees d.opening w) : ¬TranslatedTail (fun t => (orbit w t).cell) := by
  apply opposite_frontiers_exclude _ .north
  · intro after z
    obtain ⟨t,h,lt⟩ := (four_frontiers_of_capture v ok a after z.natAbs).2.2.1
    dsimp only at lt; exact ⟨t,h,by change (orbit w t).cell.2<z; omega⟩
  · intro after z
    obtain ⟨t,h,lt⟩ := (four_frontiers_of_capture v ok a after z.natAbs).2.2.2
    dsimp only at lt; exact ⟨t,h,by change z<(orbit w t).cell.2; omega⟩

end TurmiteLean.Highways.SquareCaptures

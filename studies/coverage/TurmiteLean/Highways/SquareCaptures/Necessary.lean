import TurmiteLean.Highways.SquareCaptures.Future
import TurmiteLean.Highways.SquareAtlas.TailReads

/-! An eventual copy of a clockwise square forces its recurrent turn prefix.
A cell attaining the recurrent read index can be chosen outside both transients.
Its successive exits recover the corresponding cyclic turns of the candidate word. -/
namespace TurmiteLean.Highways.SquareCaptures
open PrefixCertificate SquareCircuit SquareAtlas

private theorem eventually_outside {c : Circuit} (v : Certified c) (zs : List Cell) :
    ∃ T, ∀ t≥T, (sample c.opening t).cell∉zs := by
  let marks := zs.flatMap (fun z => (lanes (regular c)).filterMap (fun a => a.lookup (grid z)))
  have bound (ms : List Mark) : ∃ N : Nat, ∀ m∈ms, m.key.stage≤(N:Int) := by
    induction ms with
    | nil => exact ⟨0,by simp⟩
    | cons a as' ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨n+a.key.stage.toNat,?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl|tail
      · omega
      · have := h m tail; omega
  obtain ⟨n,hn⟩ := bound marks
  refine ⟨c.northTime n,fun t ht hz => ?_⟩
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp (future_live v ht)
  cases hit : a.lookup (grid (sample c.opening t).cell) with
  | none => simp [hit] at h
  | some m =>
    simp [hit] at h
    exact (Int.not_lt_of_ge (hn m (List.mem_flatMap.mpr ⟨_,hz,List.mem_filterMap.mpr ⟨a,ha,hit⟩⟩))) h

private theorem old_at_site (q : Word) (z : Cell) (t j : Nat) (h : j<(sample q t).count z) :
    ∃ u<t, (sample q u).cell=z ∧ (sample q u).read=j := by
  induction t with
  | zero => simp [sample,Model.count] at h
  | succ t ih =>
    by_cases early : j<(sample q t).count z
    · obtain ⟨u,lt,pos,r⟩ := ih early; exact ⟨u,by omega,pos,r⟩
    · by_cases pos : (sample q t).cell=z
      · refine ⟨t,by omega,pos,?_⟩
        change _ < ((_::_).count z) at h
        simp only [List.count_cons,pos,beq_self_eq_true,ite_true] at h
        unfold Model.read; rw [pos]; change ¬ j< (sample q t).history.count z at early
        unfold Model.count; omega
      · simp [sample,Model.next,Model.count,pos] at h early; omega

private theorem blank_off_track (w : Word) (z : Cell) (s : Nat)
    (miss : ∀ i<s, (orbit w i).cell≠z) : (orbit w s).symbols z=0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hz := miss s (by omega)
    simpa [orbit,step,Ne.symm hz] using ih (fun i hi => miss i (by omega))

private theorem count_off_track (q : Word) (z : Cell) (r : Nat)
    (miss : ∀ i<r, (sample q i).cell≠z) : (sample q r).count z=0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simpa [sample,Model.next,Model.count,miss r (by omega)] using ih (fun i hi => miss i (by omega))

private theorem fresh_symbol (w q : Word) (s r : Nat) (z : Cell)
    (track : ∀ k, (orbit w (s+k)).cell=(sample q (r+k)).cell)
    (left : (orbit w s).symbols z=0) (right : (sample q r).count z=0) (k : Nat) :
    (orbit w (s+k)).symbols z=(sample q (r+k)).count z % w.turns.length := by
  induction k with
  | zero => simp [left,right]
  | succ k ih =>
    change (step w (orbit w (s+k))).symbols z=((sample q (r+k)).next q).count z % w.turns.length
    simp only [step,State.read,Model.next,Model.count,List.count_cons,track k]
    by_cases hit : (sample q (r+k)).cell=z
    · simp [hit,ih,Model.count,Nat.mod_add_mod]
    · simpa [hit,Ne.symm hit,Model.count] using ih

theorem required_turns_through {c : Circuit} (v : Certified c) {index : Nat} (tail : TailCheck c index=true) (w : Word) (s r : Nat)
    (same : ∀ k, (orbit w (s+k)).cell=(orbit c.opening (r+k)).cell) (j : Nat) (hj : j<index+1) :
    w.turns[j%w.turns.length]?.getD .left=c.opening.turns[j]?.getD .left := by
  let q := c.opening
  have track (k : Nat) : (orbit w (s+k)).cell=(sample q (r+k)).cell :=
    (same k).trans (state_law v (self_agrees _) _).1
  let left := (List.range (s+1)).map (fun i => (orbit w i).cell)
  let right := (List.range (r+1)).map (fun i => (sample q i).cell)
  obtain ⟨T,out⟩ := eventually_outside v (left++right)
  obtain ⟨t,lt,high⟩ := (tail_reads v tail).2 T
  let z := (sample q t).cell
  have fresh : z∉left++right := out t lt
  have ml (i : Nat) (hi : i<s+1) : (orbit w i).cell≠z := fun eqn =>
    fresh (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eqn⟩))
  have mr (i : Nat) (hi : i<r+1) : (sample q i).cell≠z := fun eqn =>
    fresh (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eqn⟩))
  have exitAt : ∃ u, (sample q u).cell=z ∧ (sample q u).read=j := by
    by_cases eqn : j=index
    · exact ⟨t,rfl,eqn ▸ high⟩
    · have atSite : (sample q t).count z=index := high
      obtain ⟨u,_,pos,h⟩ := old_at_site q z t j (by omega)
      exact ⟨u,pos,h⟩
  obtain ⟨u,pos,read⟩ := exitAt
  have later : r<u := by
    by_cases h : u<r+1
    · exact False.elim (mr u h pos)
    · omega
  let k := u-r
  have uk : r+k=u := by dsimp [k]; omega
  have head : ∀ i, (orbit w (s+(i+1))).heading=(sample q (r+(i+1))).heading := by
    intro i
    have h : neighbour (orbit w (s+i)).cell (orbit w (s+(i+1))).heading=(orbit w (s+(i+1))).cell := rfl
    rw [track i,track (i+1)] at h
    change neighbour _ _=neighbour _ (sample q (r+(i+1))).heading at h
    have inj (z : Cell) (a b : Side) (eqn : neighbour z a=neighbour z b) : a=b := by
      cases a <;> cases b <;> simp_all [neighbour] <;> omega
    exact inj _ _ _ h
  have dir : (orbit w (s+k)).heading=(sample q (r+k)).heading := by
    obtain ⟨i,hi⟩ : ∃ i, k=i+1 := ⟨k-1,by dsimp [k]; omega⟩
    rw [hi]; exact head i
  have f := fresh_symbol w q s r z track (blank_off_track _ _ _ (fun i hi => ml i (by omega)))
    (count_off_track _ _ _ (fun i hi => mr i (by omega))) k
  have raw : (sample q (r+k)).read=j := uk ▸ read
  have here : (sample q (r+k)).cell=z := uk ▸ pos
  have symb : (orbit w (s+k)).read=j%w.turns.length := by
    rw [State.read,track,here,f,← here]; exact congrArg (·%w.turns.length) raw
  have stepDir := head k
  change Parity.turn (w.turns[(orbit w (s+k)).read]?.getD .left) (orbit w (s+k)).heading =
    Parity.turn (q.turns[(sample q (r+k)).read]?.getD .left) (sample q (r+k)).heading at stepDir
  rw [symb,raw,dir] at stepDir
  have inject (a b : Rotor) (d : Side) (h : Parity.turn a d=Parity.turn b d) : a=b := by
    cases a <;> cases b <;> cases d <;> first | rfl | contradiction
  exact inject _ _ _ stepDir

theorem required_turns {c : Circuit} (v : Certified c) (four : TailCheck c 4=true) (w : Word) (s r : Nat)
    (same : ∀ k, (orbit w (s+k)).cell=(orbit c.opening (r+k)).cell) (j : Nat) (hj : j<5) :
    w.turns[j%w.turns.length]?.getD .left=c.opening.turns[j]?.getD .left :=
  required_turns_through v four w s r same j hj

end TurmiteLean.Highways.SquareCaptures

import TurmiteLean.Highways.GrowingStrips.Reflected

/-! A colour reached in the transient gives a lower bound on the length of
any prefix that forces the complete trajectory under arbitrary extensions. -/
namespace TurmiteLean.Highways.GrowingStrips
open SweepTape

/-- The blank-start replay already reaches the last visit count allowed by
the opening at one cell of its terminal tape. -/
structure Sharp (f : Family) : Prop where
  peak : ∃ q i row, replay f.strip.opening f.strip.seedRoof f.strip.entry
      (initial f.strip.front f.strip.left f.strip.right f.strip.bottom)=some q ∧
    countAt (lookup q.cols (i:Nat)) row = f.strip.opening.turns.length

private theorem earlier_read (w : Word) (t k : Nat) (z : Cell)
    (large : k+1 ≤ (orbit w t).symbols z) : ∃ u<t, (orbit w u).read=k := by
  induction t with
  | zero => simp [orbit,blank] at large
  | succ t ih =>
    by_cases already : k+1≤(orbit w t).symbols z
    · obtain ⟨u,hu,mark⟩ := ih already; exact ⟨u,by omega,mark⟩
    · change k+1 ≤ (if z=(orbit w t).cell then ((orbit w t).read+1)%w.turns.length else (orbit w t).symbols z) at large
      split at large
      · rename_i atHead
        have h := Nat.mod_le ((orbit w t).read+1) w.turns.length
        subst z
        change ¬k+1≤(orbit w t).read at already
        exact ⟨t,by omega,by omega⟩
      · omega

private theorem seen_last (f : Family) (s : Sharp f) (k : Nat) (len : f.strip.opening.turns.length=k+1) :
    ∃ u, (orbit (f.withSuffix [.left]) u).read=k := by
  obtain ⟨q,i,j,run,peak⟩ := s.peak
  let c := f.strip
  let w := f.withSuffix [.left]
  have a : Agrees c.opening w := agrees_suffix _ _
  have rep := (replay_physical a (initial_matches w c.front c.left c.right c.bottom) run).1
  let x : Int := -(c.left:Int)+i
  have eq := rep.board x j
  have index : x - -(c.left:Int) = i := by dsimp [x]; omega
  rw [index,peak] at eq
  have lt : f.strip.opening.turns.length < w.turns.length := by simp [w,Family.withSuffix,extendWord]
  rw [Nat.mod_eq_of_lt lt,len] at eq
  let z := view (inverse c.front) (x,-(c.bottom:Int)+j)
  change (orbit w (0+c.entry)).symbols z=k+1 at eq
  obtain ⟨u,_,hu⟩ := earlier_read w _ k z (Nat.le_of_eq eq.symm)
  exact ⟨u,hu⟩

private theorem same_fields {u v : Word} (len : u.turns.length=v.turns.length)
    (path : ∀ i, (orbit u i).cell=(orbit v i).cell) (t : Nat) :
    (orbit u t).symbols=(orbit v t).symbols := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have rd : (orbit u n).read=(orbit v n).read := by simp only [State.read,ih,path]
    funext z
    simp only [orbit,step,path,rd,len,ih]

private theorem heading_of_path {u v : Word} (path : ∀ t, (orbit u t).cell=(orbit v t).cell) (n : Nat) :
    (orbit u n).heading=(orbit v n).heading := by
  cases n with
  | zero => rfl
  | succ n =>
    have same := path (n+1)
    change neighbour (orbit u n).cell (orbit u (n+1)).heading =
      neighbour (orbit v n).cell (orbit v (n+1)).heading at same
    rw [path n] at same
    generalize (orbit u (n+1)).heading=a at *
    generalize (orbit v (n+1)).heading=b at *
    cases a <;> cases b <;> simp_all [neighbour,Prod.ext_iff] <;> omega

/-- Two completions of the opening with its last letter removed give
different head positions. Thus its full length is necessary to force this
trajectory. This lower bound concerns positions at every time. -/
theorem shorter_has_counterexample (f : Family) (sharp : Sharp f) (pre : List Rotor) (r : Rotor)
    (split : f.strip.opening.turns=pre++[r]) :
    ∃ t, (orbit (f.withSuffix [.left]) t).cell ≠
      (orbit (⟨pre++[complementTurn r,.left],by simp⟩ : Word) t).cell := by
  let u := f.withSuffix [.left]
  let v : Word := ⟨pre++[complementTurn r,.left],by simp⟩
  have hu : u.turns=(pre++[r])++[.left] := by simp [u,Family.withSuffix,extendWord,split]
  have hv : v.turns=pre++[complementTurn r,.left] := rfl
  have len : u.turns.length=v.turns.length := by simp [hu,hv]
  obtain ⟨n,mark⟩ := seen_last f sharp pre.length (by simp [split])
  change (orbit u n).read=pre.length at mark
  apply Classical.byContradiction
  intro nope
  have path (t : Nat) : (orbit u t).cell=(orbit v t).cell :=
    Classical.byContradiction fun diff => nope ⟨t,diff⟩
  have mark' : (orbit v n).read=pre.length := by
    rw [← mark]; simp only [State.read,same_fields len path n,path]
  have h := heading_of_path path (n+1)
  change Parity.turn (u.turns[(orbit u n).read]?.getD .left) (orbit u n).heading =
    Parity.turn (v.turns[(orbit v n).read]?.getD .left) (orbit v n).heading at h
  rw [mark,mark',hu,hv,heading_of_path path n] at h
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h
  simp at h
  have different (a : Rotor) (d : Side) : Parity.turn a d ≠ Parity.turn (complementTurn a) d := by
    cases a <;> cases d <;> decide
  exact different r _ h

end TurmiteLean.Highways.GrowingStrips

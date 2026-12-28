import Board
namespace TurmiteLean.Highways.Islands.Edge.Direct

def OldBox (z : Cell) :=
  -49442 ≤ z.1 ∧ z.1 ≤ 49428 ∧ -49416 ≤ z.2 ∧ z.2 ≤ 49418

structure Reach (t : Nat) (p : Frame) : Prop where
  good : Fits p
  exactState : decode p=state t
  earlier : ∀ j, j<t → OldBox (Z j)

theorem head_ok {p : Frame} {t : Nat} (eq : decode p=state t) :
    pose p = head t := congrArg StripMotion.State.head eq

theorem loc_ok {p : Frame} {t : Nat} (eq : decode p=state t) : loc p=Z t :=
  congrArg StripMotion.Pose.loc (head_ok eq)

theorem next_ok {t : Nat} {p : Frame} (fit : Fits p) (eq : decode p=state t)
    (ok : allowed p.x p.y=true) : Fits (one p) ∧ decode (one p)=state (t+1) := by
  have h := one_ok fit ok
  refine ⟨h.1,?_⟩
  rw [h.2,eq]
  exact (single _).symm

theorem zero : Reach 0 (seed bytes) := ⟨seed_ok.1,seed_ok.2,fun _ j => by omega⟩

theorem Reach.next {t : Nat} {p : Frame} (h : Reach t p) (ok : prior p.x p.y=true) :
    Reach (t+1) (one p) := by
  simp [prior,UInt64.le_iff_toNat_le] at ok
  have a : allowed p.x p.y=true := by simp [allowed,UInt64.lt_iff_toNat_lt];omega
  obtain ⟨f,s⟩ := next_ok h.good h.exactState a
  refine ⟨f,s,?_⟩
  intro j hj
  by_cases less : j<t
  · exact h.earlier _ less
  rw [show j=t by omega,←loc_ok h.exactState]
  simp [loc,OldBox];omega

theorem advance_succ (n : Nat) (p : Frame) :
    advance (n+1) p=if prior p.x p.y then advance n (one p) else none := by
  unfold advance
  rw [run]
  rfl

theorem reached {t n : Nat} {p q : Frame}
    (h : Reach t p) (ok : advance n p=some q) : Reach (t+n) q := by
  induction n generalizing p t with
  | zero =>
    have eq : some p=some q := ok
    rw [←Option.some.inj eq]
    exact h
  | succ n ih =>
    rw [advance_succ] at ok
    split at ok
    · rename_i a
      rw [show t+n.succ=t+1+n by omega]
      exact ih (h.next a) ok
    · contradiction

structure Entry (p : Frame)  : Prop extends Reach proposal.start p where
  east : level .east (Z 99997574127)=49428
  north : level .north (Z 99997808476)=49418
  west : level .west (Z 99997969667)=49442
  south : level .south (Z 99998206712)=49416

private theorem gate {b : Bool} {u : Unit} (h : (guard (b=true) : Option Unit)=some u) : b=true := by
  cases b <;> first | rfl | contradiction

theorem prior_ok {p : Frame} (ok : bank (seed bytes)=some p) : Entry p := by
  unfold bank at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,ha,_,ga,b,hb,_,gb,c,hc,_,gc,d,hd,_,gd,last⟩ := ok
  have A : Reach 99997574127 a := reached zero ha
  have B : Reach 99997808476 b := reached A hb
  have C : Reach 99997969667 c := reached B hc
  have D : Reach 99998206712 d := reached C hd
  refine ⟨reached D last,?_,?_,?_,?_⟩
  · rw [←loc_ok A.exactState];exact eq_of_beq (gate ga)
  · rw [←loc_ok B.exactState];exact eq_of_beq (gate gb)
  · rw [←loc_ok C.exactState];exact eq_of_beq (gate gc)
  · rw [←loc_ok D.exactState];exact eq_of_beq (gate gd)

end TurmiteLean.Highways.Islands.Edge.Direct

import Rates
import TurmiteLean.Highways.GrowingStrips.West

namespace TurmiteLean.Highways.GrowingStrips.West.ExpansionProof
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/- The private cycle and prefix lemmas are reproduced from this repository's
short-exclusions/west/West.lean and coverage/.../GrowingStrips/Certificate.lean.
They let us step an arbitrary represented stage at its physical start time. -/
private theorem eval_map (f : Nat → Nat) (p : Pattern) (n : Nat) :
    eval n (mapPattern f p)=(eval n p).map f := by
  have rep (b : List Nat) (k : Nat) : reps (b.map f) k=(reps b k).map f := by
    induction k with
    | zero => rfl
    | succ k ih => simp [reps,ih]
  induction p with
  | nil => rfl
  | cons z p ih => cases z <;> simp [mapPattern,eval,ih,rep]

private theorem raise_eval (s : Strip) (h l r n : Nat) :
    (raise s h l r).atN n=(cut (s.atN n) h).extend (List.replicate l 0) (List.replicate r 0) := by
  simp only [raise,Strip.atN,cut,Tape.extend,eval_app,eval_map,eval_cols]

private theorem reset_sound {e b : Strip} (h : resets e b=true) (n : Nat) :
    e.atN n=b.atN (n+1) := by
  obtain ⟨l,c,r,y,d⟩ := of_decide_eq_true h
  have west := congrArg (eval n) l
  have east := congrArg (eval n) r
  simp only [normal_sound,eval_next] at west east
  simp only [Strip.atN,west,c,east,y,d]

private theorem localCycle {c : Case} (v : c.cycleCheck=true) :
    ∃ e : Strip, (∀ n, replay c.opening c.roof (c.firstDuration+n*c.increment) (c.start.atN n)=some (e.atN n)) ∧
      c.stride≤e.row ∧ c.start.dir=.north ∧ 0<c.stride ∧ 0<c.increment ∧ 0<c.firstDuration ∧
      ∀ n, (cut (e.atN n) c.stride).extend (List.replicate c.padLeft 0) (List.replicate c.padRight 0) =
        c.start.atN (n+1) := by
  have h := v
  cases ok : program c.opening c.roof c.script c.start with
  | none => simp [Case.cycleCheck,ok] at h
  | some e =>
    obtain ⟨dims,eq⟩ := Bool.and_eq_true_iff.mp (by simpa only [Case.cycleCheck,ok] using h)
    obtain ⟨lo,d,ss,ii,ff⟩ := of_decide_eq_true dims
    refine ⟨e,?_,lo,d,ss,ii,ff,?_⟩
    · intro n; change replay _ _ (cost 1 0 _+n*cost 0 1 _) _ = _
      rw [← cost_eval,program_sound ok]
    · intro n; simpa only [raise_eval] using reset_sound eq n

private theorem prefix_run {w h t a b} (ok : replay w h t a=some b) (j : Nat) (hj : j≤t) :
    ∃ m, replay w h j a=some m := by
  induction t generalizing a j with
  | zero =>
    have e : j=0 := by omega
    subst j; exact ⟨_,rfl⟩
  | succ t ih =>
    cases j with
    | zero => exact ⟨_,rfl⟩
    | succ j =>
      simp only [replay] at ok ⊢
      split at ok <;> try contradiction
      rw [ite_eq_left (by assumption)]
      cases e : fastAdvance w a with
      | none => simp [e] at ok
      | some q => exact ih (by simpa [e] using ok) j (by omega)

def law : Expansion.Law :=
  ⟨6572617,2536,32,-167,-2,by decide,by decide,by decide⟩

def X (t : Nat) := (orbit word t).cell.1
def Ready (n t : Nat) :=
  Represents word 64 (159+2*(n:Int)) (shape.atN n) (atTime word .west t)

private theorem duration (n : Nat) :
    law.cost n = specimen.firstDuration+n*specimen.increment := by
  rw [show specimen.firstDuration = 2568 by decide +kernel,
      show specimen.increment = 64 by decide +kernel]
  simp only [Expansion.Law.cost, law]
  omega

theorem circuit (entry : Entrance) : Expansion.Certificate law X Ready where
  entry := by
    simp only [Ready,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact entry
  advance := by
    intro n t h
    obtain ⟨e,walk,lo,_,_,_,_,reset⟩ := localCycle pumping
    have out := (replay_physical (agrees_original word 39) h (walk n)).1
    have rep := pad_matches (cut_matches out specimen.stride
      (show specimen.stride ≤ (e.atN n).row from lo)) specimen.padLeft specimen.padRight
    rw [reset] at rep
    have fl : 159+2*(n:Int)+(specimen.stride:Int) = 159+2*(↑(n+1 : Nat):Int) := by
      change 159+2*(n:Int)+(2:Int) = _
      omega
    rw [fl] at rep
    rw [duration]
    exact rep
  observe := by
    intro n t h
    have eq := congrArg Prod.snd h.pos
    change -X t = 159+2*(n:Int)+8 at eq
    change X t = -167 + (-2)*(n:Int)
    omega

/-- Both inequalities hold *between* stage cuts. -/
theorem band (entry : Entrance) (n t : Nat) (lo : law.time n ≤ t) (hi : t < law.time (n+1)) :
    159 + 2*(n:Int) ≤ -X t ∧ -X t < 169 + 2*(n:Int) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [law.next,duration] at hi
  obtain ⟨e,walk,_⟩ := localCycle pumping
  have a := (circuit entry).stages n
  have upper := (replay_physical (agrees_original word 39) a (walk n)).2 j (by omega)
  obtain ⟨q,hq⟩ := prefix_run (walk n) j (by omega)
  have pos := congrArg Prod.snd (replay_physical (agrees_original word 39) a hq).1.pos
  change -X (law.time n+j) < 159+2*(n:Int)+10 at upper
  change -X (law.time n+j) = 159+2*(n:Int)+q.row at pos
  omega

theorem horizontal (entry : Entrance) :
    Expansion.Rate (fun t => (X t).natAbs * (X t).natAbs) 4 32 := by
  apply law.squeeze _ 1 2 169 0
  intro n t lo hi
  obtain ⟨l,u⟩ := band entry n t lo hi
  simp only [Nat.one_mul,Nat.add_zero]
  have a : 2*n ≤ (X t).natAbs := by omega
  have b : (X t).natAbs ≤ 2*n+169 := by omega
  exact ⟨Nat.mul_le_mul a a,Nat.mul_le_mul b b⟩

end TurmiteLean.Highways.GrowingStrips.West.ExpansionProof

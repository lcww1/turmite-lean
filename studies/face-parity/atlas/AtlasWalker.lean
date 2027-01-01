import AtlasBridge
import TurmiteLean.Highways.Recurrence

/- Transport to the unchanged WordWalker and TranslatedTail of TurmiteLean. -/
namespace AtlasBridge
open TurmiteLean TurmiteLean.Highways
set_option autoImplicit false
variable {n : ℕ} [NeZero n]

def xy (x : WordAnt.Site) : Cell := (x.1,-x.2)
theorem twice (x : Cell) : xy (xy x) = x := by simp [xy]

def heading : WordAnt.Dir → TurmiteLean.Side
  | .N => .north | .S => .south | .E => .east | .W => .west

def rotor : WordAnt.Turn → Rotor
  | .L => .left | .R => .right

def literal (A : WordAnt.Word n) : Word :=
  ⟨List.ofFn (fun i => rotor (A i)), by
    apply List.ne_nil_of_length_pos
    simp [NeZero.pos n]⟩

def convertState (s : WordAnt.State n) : State :=
  ⟨xy s.site, heading s.dir, fun c => (s.phase (xy c)).val⟩

theorem oldTurn (A : WordAnt.Word n) (i : Fin n) :
    (literal A).turns[i.val]?.getD .left = rotor (A i) := by
  simp [literal, i.isLt]

theorem direction (t : WordAnt.Turn) (d : WordAnt.Dir) :
    heading (WordAnt.turn t d) = Parity.turn (rotor t) (heading d) := by
  cases t <;> cases d <;> rfl

theorem travel (x : WordAnt.Site) (d : WordAnt.Dir) :
    xy (WordAnt.ahead x d) = neighbour (xy x) (heading d) := by
  cases d <;> simp [WordAnt.ahead, neighbour, heading, xy] <;> omega

theorem mappedStep (A : WordAnt.Word n) (s : WordAnt.State n) :
    convertState (WordAnt.step A s) = step (literal A) (convertState s) := by
  simp only [convertState, WordAnt.step, step, State.read, twice, oldTurn, travel, direction]
  congr 1
  funext c
  by_cases h : c = xy s.site
  · subst c
    simp [twice, literal, Fin.val_add, Nat.add_mod_mod]
  · have k : xy c ≠ s.site := by
      intro e
      apply h
      rw [← e, twice]
    simp [h,k]

theorem mappedRun (A : WordAnt.Word n) (t : ℕ) :
    convertState (WordAnt.run A (WordAnt.blank n (0,0) .N) t) = orbit (literal A) t := by
  induction t with
  | zero => simp [WordAnt.run, WordAnt.blank, orbit, blank, convertState, heading, xy]
  | succ t ih => rw [WordAnt.run, mappedStep, ih, orbit]

theorem lagOfTail (P : ℕ → Cell) (h : TranslatedTail P) : Translates P := by
  obtain ⟨s,p,hp,d,hd,blocks⟩ := h
  refine ⟨s,p,hp,d,hd,?_⟩
  intro t ht
  let k := (t-s)/p
  let j := (t-s)%p
  have hj : j < p := Nat.mod_lt _ hp
  have eq : s+p*k+j = t := by
    have := Nat.mod_add_div (t-s) p
    unfold k j
    omega
  have eq' : s+p*(k+1)+j = t+p := by rw [Nat.mul_succ]; omega
  rw [← eq', blocks _ _ hj, ← eq, blocks _ _ hj]
  apply Prod.ext <;> simp [PrefixCertificate.shift, add_mul, add_assoc]

theorem transfer (A : WordAnt.Word n) (h : Excluded A) :
    ¬ TranslatedTail (fun t => (orbit (literal A) t).cell) := by
  have e : (fun t => (orbit (literal A) t).cell) =
      position A (WordAnt.blank n (0,0) .N) := by
    funext t
    rw [← mappedRun]
    rfl
  rw [e]
  exact fun ht => h (lagOfTail _ ht)

#print axioms AtlasBridge.mappedRun
#print axioms AtlasBridge.transfer
end AtlasBridge

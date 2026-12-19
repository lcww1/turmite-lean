import TurmiteLean.Highways.GrowingStrips.Family
namespace TurmiteLean.Highways.GrowingStrips.West
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def word : Word := ⟨[.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩
def opening := prefixOf word 39

def shape : Strip :=
  ⟨[.col 58052056939650246498062336,.col 38718693172157199631261697,.col 19366437632326646347366407,.col 19361712959719292595658763,.col 19361710652750314772434958,.col 19361710653031858518966289,.col 19361710653031789749149713,.col 19361710653031789732368404,.col 19361710653031789732364305,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.many [19361710653031789732364304,19361710653031789732364304],.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710653031789732364304,.col 19361710652750177266356237,.col 19361710652749971057582090,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19361710652468427327832072,.col 19352262459893543077957637,.col 4723519967461677998082,.col 0,.col 0,.col 0],
   19352260152924359012388864,
   [.col 0,.col 0,.col 0,.col 0,.col 0,.col 0], 8, .north⟩

def script : List Cmd := [.walk 437,.pass false 1 20 [158553072159889413357543948304,158553072159889413357543948304],.walk 452,.pass true 0 4 [158572419695369730293984460816,158572419695369730293984460816],.walk 190,.pass false 0 4 [158572419696522933273568018448,158572419696522933273568018448],.walk 102,.pass true 0 4 [158572419696523214817264205840,158572419696523214817264205840],.walk 482,.pass false 1 20 [158572429145868711068631629840,158572429145868711068631629840],.walk 340,.pass true 0 4 [158572429147021914048215187472,158572429147021914048215187472],.walk 246,.pass false 0 4 [324756354250088013034797779714064,324756354250088013034797779714064],.walk 146,.pass true 0 4 [324835601755415391206458118963216,324835601755415391206458118963216],.walk 173]

def specimen : Case :=
  ⟨opening,.west,0,0,0,6572617,167,2,0,2,shape,script⟩

theorem pumping : specimen.cycleCheck=true := by decide +kernel

/- The cycle algebra below separates the entry from the existing strip checker. -/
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

theorem stride (X : Nat → Int) (A P : Nat) (u : Int)
    (ht : ∀ t, A ≤ t → X (t+P) = X t + u) (t : Nat) (h : A ≤ t) (j : Nat) :
    X (t+P*j) = X t + j*u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ht _ (by omega), ih, Int.natCast_succ, Int.add_mul]
    omega

/-- At multiples of the alleged period, three consecutive samples force
the second difference of the clock times the drift to be zero. -/
theorem quadratic (X : Nat → Int) (T a b : Nat) (x d : Int)
    (ha : a>0) (hb : b>0) (hd : d≠0)
    (sample : ∀ j : Nat, X (T+j*(a+b*j)) = x+d*j)
    (A P : Nat) (hP : P>0) (u : Int)
    (ht : ∀ t, A≤t → X (t+P) = X t+u) : False := by
  have pat (j : Nat) (hj : A ≤ j) :
      x+d*(P:Int)*j = X (T+P*A) + (((j:Int)*(a+b*P*j)-A)*u) := by
    have hp : A ≤ P*A := Nat.le_mul_of_pos_left A hP
    let m := j*(a+b*P*j)
    have hm : A ≤ m := Nat.le_trans hj (Nat.le_mul_of_pos_right j (by omega))
    have eq := stride X A P u ht (T+P*A) (by omega) (m-A)
    rw [Nat.add_assoc,← Nat.mul_add, Nat.add_sub_of_le hm] at eq
    have c : P*m = P*j*(a+b*(P*j)) := by unfold m; grind
    rw [c, sample, Int.natCast_sub hm] at eq
    unfold m at eq
    simp only [Int.natCast_mul, Int.natCast_add] at eq
    grind
  have g := pat A (by omega)
  have h := pat (A+1) (by omega)
  have k := pat (A+2) (by omega)
  simp only [Int.natCast_add, Int.natCast_one] at h k
  have e : 2*(b:Int)*P*u = 0 := by grind
  have hu : u = 0 := (Int.mul_eq_zero.mp e).resolve_left
    ((Int.mul_ne_zero (by omega) (by omega)))
  rw [hu, Int.mul_zero] at g h
  have : d*(P:Int) = 0 := by grind
  exact Int.mul_ne_zero hd (by omega) this


/-- In the west-facing frame, (i,j) means the physical point (−j,i).
The equality of tapes includes every point of the half-plane x ≤ −159. -/
def Entrance := Represents word 64 159 (shape.atN 0) (atTime word .west 6572617)

theorem stages (entry : Entrance) (n : Nat) :
    Represents word 64 (159+2*(n:Int)) (shape.atN n)
      (atTime word .west (specimen.time n)) := by
  obtain ⟨e,walk,lo,_,_,_,_,reset⟩ := localCycle pumping
  induction n with
  | zero => simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero]; exact entry
  | succ n ih =>
    have out := (replay_physical (agrees_original word 39) ih (walk n)).1
    have rep := pad_matches (cut_matches out specimen.stride (show specimen.stride≤(e.atN n).row from lo))
      specimen.padLeft specimen.padRight
    rw [reset] at rep
    have fl : 159+2*(n:Int)+(specimen.stride:Int) = 159+2*(↑(n+1 : Nat):Int) := by
      change 159+2*(n:Int)+(2:Int) = _
      omega
    rw [fl] at rep
    exact rep

theorem clock (n : Nat) : specimen.time n = 6572617+n*(2536+32*n) := by
  have k : specimen.firstDuration = 2568 := by decide +kernel
  have i : specimen.increment = 64 := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Case.time, k,i,ih]
    grind

theorem position (entry : Entrance) (n : Nat) :
    (orbit word (6572617+n*(2536+32*n))).cell.1 = -167 + (-2)*(n:Int) := by
  have a := congrArg Prod.snd (stages entry n).pos
  rw [clock] at a
  change -(orbit word _).cell.1 = 159+2*(n:Int)+(8:Int) at a
  omega

theorem no_highway (entry : Entrance) :
    ¬TranslatedTail (fun t => (orbit word t).cell) := by
  rintro ⟨s,p,hp,v,_,tail⟩
  apply quadratic (fun t => (orbit word t).cell.1) 6572617 2536 32 (-167) (-2)
    (by decide) (by decide) (by decide) (position entry) s p hp v.1
  intro t ht
  let i := (t-s)/p
  let j := (t-s)%p
  have hj : j<p := Nat.mod_lt _ hp
  have e : s+p*i+j=t := by
    have h:=Nat.mod_add_div (t-s) p
    unfold i j
    omega
  have g : s+p*(i+1)+j=t+p := by rw [Nat.mul_succ];omega
  have a := congrArg Prod.fst (tail i j hj)
  have b := congrArg Prod.fst (tail (i+1) j hj)
  rw [e] at a
  rw [g] at b
  simp only [PrefixCertificate.shift,Int.natCast_succ,Int.add_mul,Int.one_mul] at a b
  omega

#print axioms no_highway
end TurmiteLean.Highways.GrowingStrips.West

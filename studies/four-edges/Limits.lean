import Model

namespace TurmiteLean.Highways.Islands
open Memory Excursions Short
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Z := pos rule blank
abbrev D := dir rule blank
abbrev R := turnAt rule blank

/-- One horizontal move and one vertical move in either order. -/
theorem two_steps (h : Side) (t : Nat) :
    level h (Z (t+2)) = level h (Z t) + 1 ∨
    level h (Z (t+2)) = level h (Z t) - 1 := by
  unfold Z
  rw [next_pos rule blank (t+1),next_dir rule blank (t+1),next_pos rule blank t]
  cases h <;> cases dir rule blank (t+1) <;> cases letter rule (old rule blank (t+1)) <;>
    simp [neighbour,level,view,Parity.turn,Parity.turnLeft,Parity.turnRight] <;> omega

theorem half_speed (h : Side) (t k : Nat) :
    2*(level h (Z (t+k)) - level h (Z t)) ≤ (k:Int)+1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain _|k := k
    · simp
    obtain _|k := k
    · have := step_bound (s:=blank) h t
      change 2 * (level h (pos rule blank (t+1)) - level h (pos rule blank t)) ≤ (1:Int)+1
      omega
    have u := ih k (by omega)
    have e := two_steps h (t+k)
    rw [show t+k.succ.succ=t+k+2 by omega]
    omega

theorem two_parity (h : Side) (t k : Nat) :
    (level h (Z (t+2*k)) - level h (Z t)) % 2 = (k:Int) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := two_steps h (t+2*k)
    rw [show t+2*(k+1)=t+2*k+2 by omega]
    omega

theorem drift_parity {a p : Nat} {v : Cell} (tr : Translates rule blank a p v)
    (h : Side) : (level h v) % 2 = ((p:Int)/2)%2 := by
  have u := two_parity h a (p/2)
  have := even_period tr
  unfold Z at u
  rw [show 2*(p/2)=p by omega, tr a (by omega),add_level] at u
  omega

variable {t n a p : Nat} {q : Frame} {h : Side} {u v : Cell}

structure Matches (h : Side) (u : Cell) (t : Nat) (q : Frame) : Prop where
  here : q.z = view h u (Z t)
  facing : q.d = face h (D t)
  known : ∀ c, 0 ≤ (view h u c).1 → ink rule blank t c = q.f (view h u c)

theorem Matches.turn (m : Matches h u t q) (ge : 0 ≤ q.z.1) :
    R t = letter rule (q.f q.z) := by
  rw [m.here] at ge ⊢
  exact congrArg (letter rule) (m.known (Z t) ge)

theorem Matches.advance (m : Matches h u t q) :
    Matches h u (t+1) (q.after (R t)) := by
  constructor
  · change neighbour q.z (Parity.turn (R t) q.d) = view h u (pos rule blank (t+1))
    rw [next_pos,next_dir,view_move,turn_face,m.here,m.facing]
    rfl
  · change Parity.turn (R t) q.d = face h (dir rule blank (t+1))
    rw [next_dir,turn_face,m.facing]
    rfl
  · intro c hc
    rw [next_ink,m.known c hc]
    simp only [Frame.after,m.here]
    split
    · rename_i he
      subst c
      have kn : old rule blank t = q.f (view h u (Z t)) := m.known (Z t) hc
      rw [kn,ite_eq_right (by change ¬ (view h u (Z t)).1 < 0; exact Int.not_lt.mpr hc), ite_eq_left rfl]
      rfl
    · rename_i ne
      rw [show (if (view h u (Z t)).1 < 0 then q.f else
         fun b => if b=view h u (Z t) then (q.f (view h u (Z t))+1)%16 else q.f b)
           (view h u c) = q.f (view h u c) by
             split
             · rfl
             · simp only [view_inj,ite_eq_right (show c ≠ Z t from ne)]]

def stream (t : Nat) : Nat → List Rotor
  | 0 => []
  | k+1 => R t :: stream (t+1) k

theorem recorded (m : Matches h u t q) (n : Nat) :
    accepts q (stream t n) = true := by
  induction n generalizing t q with
  | zero => rfl
  | succ n ih =>
    simp only [stream,accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨?_,ih m.advance⟩
    by_cases he : q.z.1<0
    · exact Or.inl he
    · exact Or.inr (m.turn (by omega)).symm

theorem search_sound (m : Matches h u t q) (rev : List Rotor)
    (below : ∀ j, t≤j → j<t+n → level h (Z j) ≤ level h u)
    (reach : level h (Z (t+n)) = level h u + 1) (endD : D (t+n) = h)
    (again : rev.reverse ++ stream t n = stream (t+n) p) :
    possible n q rev = true := by
  induction n generalizing q t rev with
  | zero =>
    rw [Nat.add_zero] at reach
    have zx : q.z.1=1 := by rw [m.here,first_coord];omega
    have hd : q.d=.east := by
      rw [m.facing,show D t=h from endD];cases h <;> rfl
    rw [stream,List.append_nil] at again
    simp only [possible,zx,hd,decide_true,Bool.true_and,again]
    exact recorded m p
  | succ n ih =>
    have bound := half_speed h t (n+1)
    have ok : ¬(q.z.1 ≥ 1 ∨ 2*(1-q.z.1) > (n:Int)+2) := by
      rw [m.here,first_coord]
      have := below t (by omega) (by omega)
      omega
    have e : t+n.succ=t+1+n := by omega
    rw [e] at below reach endD
    have next : possible n (q.after (R t)) (R t::rev)=true := by
      apply ih m.advance _ (fun j l => below j (by omega)) reach endD
      rw [stream,e] at again
      simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using again
    rw [possible,ite_eq_right ok]
    split
    · cases k : R t <;> rw [k] at next <;> simp [next]
    · rename_i ge
      rw [m.turn (by omega)] at next
      exact next

theorem same_dir (tr : Translates rule blank a p v) (ht : a<t) : D (t+p)=D t := by
  cases t with
  | zero => omega
  | succ t =>
    rw [show t+1+p=t+p+1 by omega]
    exact following tr (by omega)

theorem same_stream (tr : Translates rule blank a p v) (ht : a<t) (n : Nat) :
    stream t n = stream (t+p) n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have eq : Parity.turn (R (t+p)) (D (t+p)) = Parity.turn (R t) (D t) :=
      following tr (by omega)
    rw [same_dir tr ht] at eq
    have turn : R t = R (t+p) := by
      have inj (d : Side) (r r' : Rotor) (e : Parity.turn r d = Parity.turn r' d) : r'=r := by
        cases d <;> cases r <;> cases r' <;> first | rfl | contradiction
      exact inj _ _ _ eq
    rw [stream,stream,turn,ih (by omega : a<t+1),show t+1+p=t+p+1 by omega]

theorem records (tr : Translates rule blank a p v) (one : level h v = 1) :
    ∃ t, a+p < t ∧ D t=h ∧ ∀ i, i<t → level h (Z i) < level h (Z t) := by
  have lin (k : Nat) : level h (pos rule blank (a+k*p)) = level h (Z a)+(k:Int) := by
    induction k with
    | zero => simp [Z]
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,tr _ (by omega),add_level,one,ih]
      omega
  let k := ((a:Int)+p+1-level h (Z a)).toNat
  have found : ∃ t, (a:Int)+p < level h (Z t) := by
    refine ⟨a+k*p,?_⟩
    change _ < level h (pos rule blank (a+k*p))
    rw [lin]
    unfold k;omega
  obtain ⟨j,above,prior⟩ := exists_least_nat _ found
  have later : a+p < j := by
    have ub : level h (Z j) ≤ 0+(j:Int) := by
      have l := many_bound (s:=blank) h 0 j
      rw [Nat.zero_add,show level h (pos rule blank 0)=0 by cases h <;> rfl] at l
      exact l
    omega
  have before : ∀ i, i<j → level h (Z i) < level h (Z j) := by
    intro i lt;have := prior i lt;omega
  refine ⟨j,later,?_,before⟩
  obtain _ | j := j
  · omega
  apply first_heading h (Z j)
  exact before j (by omega)

theorem must_pass (tr : Translates rule blank a p v) (one : level h v = 1) :
    possible p first [] = true := by
  obtain ⟨j,late,enter,early⟩ := records tr one
  have m : Matches h (Z j) j first := by
    constructor
    · simp [first,view]; cases h <;> rfl
    · rw [enter];cases h <;> rfl
    · intro c hc
      rw [first_coord] at hc
      rw [untouched (Nat.zero_le j) (fun i _ lt e => by
        have : level h (pos rule blank i) < level h (Z j) := early i lt
        rw [e] at this;omega)]
      rfl
  apply search_sound m (p:=p) []
  · intro i l b
    have h0 : pos rule blank i = shift v (pos rule blank (i-p)) := by
      rw [← tr (i-p) (by omega),Nat.sub_add_cancel (by omega)]
    have := early (i-p) (by omega)
    unfold Z at *
    rw [h0,add_level,one];omega
  · unfold Z;rw [tr j (by omega),add_level,one]
  · rw [same_dir tr (by omega),enter]
  · exact same_stream tr (by omega) p

end TurmiteLean.Highways.Islands


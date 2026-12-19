import TurmiteLean.Highways.GrowingStrips.Program

namespace TurmiteLean.Highways.GrowingStrips
open SweepTape

def mapPattern (f : Nat → Nat) : Pattern → Pattern
  | [] => []
  | .col x::p => .col (f x)::mapPattern f p
  | .many b::p => .many (b.map f)::mapPattern f p

private theorem eval_map (f : Nat → Nat) (p : Pattern) (n : Nat) :
    eval n (mapPattern f p)=(eval n p).map f := by
  have rep (b : List Nat) (k : Nat) : reps (b.map f) k=(reps b k).map f := by
    induction k with
    | zero => rfl
    | succ k ih => simp [reps,ih]
  induction p with
  | nil => rfl
  | cons z p ih => cases z <;> simp [mapPattern,eval,ih,rep]

def raise (s : Strip) (h l r : Nat) : Strip :=
  let cut := fun c => c/4096^h
  ⟨mapPattern cut s.west ++ (List.replicate l 0).map .col,cut s.here,
    mapPattern cut s.east ++ (List.replicate r 0).map .col,s.row-h,s.dir⟩

private theorem raise_eval (s : Strip) (h l r n : Nat) :
    (raise s h l r).atN n=(cut (s.atN n) h).extend (List.replicate l 0) (List.replicate r 0) := by
  simp only [raise,Strip.atN,cut,Tape.extend,eval_app,eval_map,eval_cols]

def resets (e b : Strip) : Bool :=
  decide (normal e.west=normal (next b.west) ∧ e.here=b.here ∧
    normal e.east=normal (next b.east) ∧ e.row=b.row ∧ e.dir=b.dir)

private theorem reset_sound {e b : Strip} (h : resets e b=true) (n : Nat) :
    e.atN n=b.atN (n+1) := by
  obtain ⟨l,c,r,y,d⟩ := of_decide_eq_true h
  have west := congrArg (eval n) l
  have east := congrArg (eval n) r
  simp only [normal_sound,eval_next] at west east
  simp only [Strip.atN,west,c,east,y,d]

structure Case where
  opening : Word
  front : Side
  left : Nat
  right : Nat
  bottom : Nat
  entry : Nat
  height : Nat
  stride : Nat
  padLeft : Nat
  padRight : Nat
  start : Strip
  script : List Cmd

def Case.roof (c : Case) := c.start.row+c.stride
def Case.seedRoof (c : Case) := c.height+c.bottom
def Case.firstDuration (c : Case) := cost 1 0 c.script
def Case.increment (c : Case) := cost 0 1 c.script
def Case.time (c : Case) : Nat → Nat
  | 0 => c.entry
  | n+1 => c.time n + (c.firstDuration+n*c.increment)

def Case.level (c : Case) (n : Nat) := (c.height:Int) + n*(c.stride:Int)
def Case.initialCut (c : Case) := c.seedRoof-c.start.row

def Case.cycleCheck (c : Case) : Bool :=
  match program c.opening c.roof c.script c.start with
  | none => false
  | some e => decide (c.stride≤e.row ∧ c.start.dir=.north ∧ 0<c.stride ∧
      0<c.increment ∧ 0<c.firstDuration) && resets (raise e c.stride c.padLeft c.padRight) c.start

structure Verified (c : Case) : Prop where
  seed : ∃ q, replay c.opening c.seedRoof c.entry (initial c.front c.left c.right c.bottom)=some q ∧
    c.start.row≤c.seedRoof ∧ c.initialCut≤q.row ∧ cut q c.initialCut=c.start.atN 0
  cycle : c.cycleCheck=true

private theorem localCycle {c : Case} (v : Verified c) :
    ∃ e : Strip, (∀ n, replay c.opening c.roof (c.firstDuration+n*c.increment) (c.start.atN n)=some (e.atN n)) ∧
      c.stride≤e.row ∧ c.start.dir=.north ∧ 0<c.stride ∧ 0<c.increment ∧ 0<c.firstDuration ∧
      ∀ n, (cut (e.atN n) c.stride).extend (List.replicate c.padLeft 0) (List.replicate c.padRight 0) =
        c.start.atN (n+1) := by
  have h := v.cycle
  cases ok : program c.opening c.roof c.script c.start with
  | none => simp [Case.cycleCheck,ok] at h
  | some e =>
    obtain ⟨dims,eq⟩ := Bool.and_eq_true_iff.mp (by simpa only [Case.cycleCheck,ok] using h)
    obtain ⟨lo,d,ss,ii,ff⟩ := of_decide_eq_true dims
    refine ⟨e,?_,lo,d,ss,ii,ff,?_⟩
    · intro n; change replay _ _ (cost 1 0 _+n*cost 0 1 _) _ = _
      rw [← cost_eval,program_sound ok]
    · intro n; simpa only [raise_eval] using reset_sound eq n

private def xbase (c : Case) (n : Nat) : Int := -(c.left:Int)-(n:Int)*c.padLeft
private def floor (c : Case) (n : Nat) : Int := c.level n-c.start.row

private theorem stages {c : Case} (v : Verified c) {w : Word} (agree : Agrees c.opening w) (n : Nat) :
    Represents w (xbase c n) (floor c n) (c.start.atN n) (atTime w c.front (c.time n)) := by
  obtain ⟨e,run,lo,_,_,_,_,reset⟩ := localCycle v
  induction n with
  | zero =>
    obtain ⟨q,seed,bl,cl,eq⟩ := v.seed
    have h := (replay_physical agree (initial_matches w c.front c.left c.right c.bottom) seed).1
    have trimmed := cut_matches h c.initialCut cl
    rw [eq] at trimmed
    have off : -(c.bottom:Int)+c.initialCut=floor c 0 := by
      unfold Case.initialCut
      rw [Int.ofNat_sub bl]; simp [floor,Case.level,Case.seedRoof]; omega
    simpa only [off,xbase,Case.time,Int.natCast_zero,Int.zero_mul,Int.sub_zero,Nat.zero_add] using trimmed
  | succ n ih =>
    have h := (replay_physical agree ih (run n)).1
    have lifted := pad_matches (cut_matches h c.stride (show c.stride≤(e.atN n).row from lo)) c.padLeft c.padRight
    rw [reset] at lifted
    have xb : xbase c n - c.padLeft = xbase c (n+1) := by simp [xbase,Int.add_mul]; omega
    have fl : floor c n + c.stride = floor c (n+1) := by simp [floor,Case.level,Int.add_mul]; omega
    simpa only [xb,fl,Case.time] using lifted

theorem reaches {c : Case} (v : Verified c) {w : Word} (agree : Agrees c.opening w) (n : Nat) :
    (view c.front (orbit w (c.time n)).cell).2 = c.level n := by
  have h := congrArg Prod.snd (stages v agree n).pos
  change (view _ _).2 = floor c n + c.start.row at h
  unfold floor at h; omega

theorem first_reach {c : Case} (v : Verified c) {w : Word} (agree : Agrees c.opening w) (n t : Nat) (early : t<c.time n) :
    (view c.front (orbit w t).cell).2 < c.level n := by
  obtain ⟨e,run,_,_,ss,_,_,_⟩ := localCycle v
  induction n generalizing t with
  | zero =>
    obtain ⟨q,seed,_,_,_⟩ := v.seed
    have h := (replay_physical agree (initial_matches w c.front c.left c.right c.bottom) seed).2 t early
    change (view _ (orbit _ (0+t)).cell).2 < -(c.bottom:Int)+c.seedRoof at h
    simp [Case.seedRoof] at h; simp [Case.level]; omega
  | succ n ih =>
    have stepLevel : c.level (n+1)=c.level n+c.stride := by simp [Case.level,Int.add_mul,Int.add_assoc]
    rw [stepLevel]
    by_cases pre : t<c.time n
    · have h := ih t pre; omega
    · have b := (replay_physical agree (stages v agree n) (run n)).2 (t-c.time n)
        (by change t<c.time n+_ at early; omega)
      rw [show c.time n+(t-c.time n)=t by omega] at b
      change (view _ _).2 < floor c n + c.roof at b
      unfold floor Case.roof at b; simp only [Int.natCast_add] at b; omega

theorem timing (c : Case) (n : Nat) :
    c.time (n+2)-c.time (n+1)=(c.time (n+1)-c.time n)+c.increment := by
  simp only [Case.time,Nat.add_sub_cancel_left,Nat.succ_mul]; omega

theorem positive {c : Case} (v : Verified c) : 0<c.stride ∧ 0<c.increment ∧ 0<c.firstDuration := by
  obtain ⟨_,_,_,_,hs,hi,hd,_⟩ := localCycle v
  exact ⟨hs,hi,hd⟩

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

private theorem agree_pose {w w' x y a h t u} (p : Represents w x y a (atTime w h t))
    (p' : Represents w' x y a (atTime w' h u)) :
    (orbit w t).cell=(orbit w' u).cell ∧ (orbit w t).heading=(orbit w' u).heading := by
  have cell := p.pos.trans p'.pos.symm
  have dir := p.heading.trans p'.heading.symm
  change view h _=view h _ at cell
  change face h _=face h _ at dir
  have inj (h : Side) (u v : Cell) (eq : view h u=view h v) : u=v := by
    obtain ⟨a,b⟩ := u; obtain ⟨x,y⟩ := v; cases h <;> simp_all [view,Prod.ext_iff]
  have hd (h a b : Side) (eq : face h a=face h b) : a=b := by
    cases h <;> cases a <;> cases b <;> simp_all [face,Parity.turnLeft,Parity.turnRight,Side.opposite]
  exact ⟨inj h _ _ cell,hd h _ _ dir⟩

private theorem stage_interval (c : Case) (hd : 0<c.firstDuration) (k : Nat) :
    ∃ n, c.time n≤c.entry+k ∧ c.entry+k<c.time (n+1) := by
  induction k with
  | zero => exact ⟨0,by simp [Case.time],by simp [Case.time,hd]⟩
  | succ k ih =>
    obtain ⟨n,lo,hi⟩ := ih
    by_cases still : c.entry+(k+1)<c.time (n+1)
    · exact ⟨n,by omega,still⟩
    · refine ⟨n+1,by omega,?_⟩
      change c.entry+(k+1)<c.time (n+1)+(c.firstDuration+(n+1)*c.increment); omega

/-- From stage n onwards the entire orbit stays in the half-plane above the
floor of that stage. This controls every interior step of the sweep. -/
theorem escapes {c : Case} (v : Verified c) {w : Word} (a : Agrees c.opening w) (z : Int) :
    ∃ s, ∀ t ≥ s, z < (view c.front (orbit w t).cell).2 := by
  obtain ⟨e,run,_,_,hs,_,hd,_⟩ := localCycle v
  let N := (z+(c.start.row:Int)).toNat+1
  have mono {n m : Nat} (le : n≤m) : c.time n≤c.time m := by
    induction le with
    | refl => omega
    | step _ ih => rw [Case.time]; omega
  have after : c.entry≤c.time N := mono (Nat.zero_le N)
  refine ⟨c.time N,?_⟩
  intro t later
  obtain ⟨n,lo,hi⟩ := stage_interval c hd (t-c.entry)
  rw [show c.entry+(t-c.entry)=t by omega] at lo hi
  have ge : N≤n := by
    by_cases small : n+1≤N
    · have bound := mono small; omega
    · omega
  obtain ⟨q,part⟩ := prefix_run (run n) (t-c.time n) (by change t<c.time n+_ at hi; omega)
  have pose := congrArg Prod.snd (replay_physical a (stages v a n) part).1.pos
  change (view c.front (orbit w (c.time n+(t-c.time n))).cell).2=floor c n+q.row at pose
  rw [show c.time n+(t-c.time n)=t by omega] at pose
  have width : (n:Int) ≤ (n:Int)*c.stride := by exact_mod_cast Nat.le_mul_of_pos_right n hs
  dsimp [N] at ge
  unfold floor Case.level at pose
  omega

/-- All compatible rules have the same physical head and heading at every
step, including the transient and the interiors of arbitrarily long passes. -/
theorem same_path {c : Case} (v : Verified c) {w w' : Word}
    (aw : Agrees c.opening w) (av : Agrees c.opening w') (t : Nat) :
    (orbit w t).cell=(orbit w' t).cell ∧ (orbit w t).heading=(orbit w' t).heading := by
  by_cases early : t≤c.entry
  · obtain ⟨q,seed,_,_,_⟩ := v.seed
    obtain ⟨m,sub⟩ := prefix_run seed t early
    have left := (replay_physical aw (initial_matches w c.front c.left c.right c.bottom) sub).1
    have right := (replay_physical av (initial_matches w' c.front c.left c.right c.bottom) sub).1
    simpa only [Nat.zero_add] using agree_pose left right
  · obtain ⟨e,run,_,_,_,_,hd,_⟩ := localCycle v
    obtain ⟨n,lo,hi⟩ := stage_interval c hd (t-c.entry)
    rw [show c.entry+(t-c.entry)=t by omega] at lo hi
    obtain ⟨m,sub⟩ := prefix_run (run n) (t-c.time n) (by change t<c.time n+_ at hi; omega)
    have left := (replay_physical aw (stages v aw n) sub).1
    have right := (replay_physical av (stages v av n) sub).1
    simpa only [show c.time n+(t-c.time n)=t by omega] using agree_pose left right

end TurmiteLean.Highways.GrowingStrips

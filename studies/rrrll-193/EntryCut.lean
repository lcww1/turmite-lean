import Motion

namespace WordAnt.Discount
open Sharp
set_option autoImplicit false
set_option maxHeartbeats 1200000

def height (f : Site → ℤ) (pos : Bool) (h r : Site) : ℤ :=
  if pos then f r - f h else f h - f r

def beyond (f : Site → ℤ) (pos : Bool) (h : Site) (j : ℕ) :=
  {r | (j : ℤ) < height f pos h r ∧ col r = col h}

def Wall (S : Set Site) (y : Site) (d : Dir) (side : Bool) : Prop :=
  ∀ i j : ℤ, (if side then i < 0 else 0 < j) → slot y d i j ∉ S

theorem wall {n : ℕ} [NeZero n] (W : Word n) (s : State n) (t : ℕ)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool) (j : ℕ)
    (a : W ((run W s t).phase (run W s t).site) = .L)
    (out : roomAt W s t ∉ beyond f pos (roomAt W s 0) j)
    (yes : roomAt W s (t+1) ∈ beyond f pos (roomAt W s 0) j) :
    ∃ side, Wall (beyond f pos (roomAt W s 0) j) (run W s (t+1)).site (run W s (t+1)).dir side := by
  have o : ¬ (j : ℤ) < height f pos (roomAt W s 0) (roomAt W s t) :=
    fun b => out ⟨b,col_roomAt W s t⟩
  have y : (j : ℤ) < height f pos (roomAt W s 0) (roomAt W s (t+1)) := yes.1
  generalize roomAt W s 0 = h at o y ⊢
  unfold roomAt at o y
  rw [run, step_site, step_dir, a] at y ⊢
  generalize (run W s t).site = z at o y ⊢
  generalize (run W s t).dir = d at o y ⊢
  have no (v : Site) (hv : height f pos h v ≤ j) : v ∉ beyond f pos h j :=
    fun u => (not_lt.mpr hv) u.1
  rcases axis with rfl|rfl <;> cases d <;> cases pos <;>
    first | (use true; intro i k b; apply no; simp only [slot, loc, along, ahead, turn, rightRoom,
             height,ite_true,Bool.false_eq_true,ite_false] at b o y ⊢; omega)
          | (use false; intro i k b; apply no; simp only [slot, loc, along, ahead, turn, rightRoom,
             height,ite_true,Bool.false_eq_true,ite_false] at b o y ⊢; omega)

def fits (side : Bool) (v w : ℕ) : Bool :=
  w.beq v || (Nat.beq (w%8) 5 && (bif side then Nat.blt (w/512) 32 else Nat.blt 32 (w/8%64)))

def Gates (l : ℕ → Option Row) : Prop :=
  ∀ side : Bool, ∀ v : ℕ, v = 16650 ∨ v = 16651 →
    ∃ i r, l i = some r ∧ r.c ≤ 97 ∧ r.known.all (fits side v) = true

theorem opening {n : ℕ} [NeZero n] {W : Word n} (he : Even (lefts W n)) (hW : Separate W)
    (s : State n) (S : Set Site) (a : W (s.phase s.site) = .L)
    {l : ℕ → Option Row} (gates : Gates l)
    (sh : ∃ side, Wall S (step W s).site (step W s).dir side) :
    ∃ i r, l i = some r ∧ r.c ≤ 97 ∧
      ∀ w ∈ r.known, Says W (step W s) S (step W s).site (step W s).dir w := by
  let y := (step W s).site
  let d := (step W s).dir
  have site : loc y d 0 1 = s.site := by
    unfold y d
    rw [step_site, step_dir, a]
    exact enter_site s
  obtain ⟨side, sh⟩ := sh
  have ent : ∃ v, (v = 16650 ∨ v = 16651) ∧ Says W (step W s) S y d v := by
    cases v : ajar W s s.site with
    | false =>
      refine ⟨16650, Or.inl rfl, fun _ => ?_, fun k => by contradiction, fun k => by contradiction⟩
      change On W (step W s) (loc y d 0 1) 2
      rw [site]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [ajar_step W he]; simp [v,a]⟩))
    | true =>
      refine ⟨16651, Or.inr rfl, fun _ => ?_, fun k => by contradiction, fun k => by contradiction⟩
      change On W (step W s) (loc y d 0 1) 3
      rw [site]
      refine Or.inr (Or.inr (Or.inr ⟨rfl, by rw [ajar_step W he]; simp [v,a], ?_⟩))
      rw [step_phase,ite_eq_left rfl]
      exact (hW.at_ajar v).2
  obtain ⟨v,hv,mark⟩ := ent
  obtain ⟨i,r,e,c,p⟩ := gates side v hv
  refine ⟨i,r,e,c,fun w hw => ?_⟩
  have ok := List.all_eq_true.mp p w hw
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with same|⟨kind,b⟩
  · rwa [Nat.eq_of_beq_eq_true same]
  · have := Nat.eq_of_beq_eq_true kind
    refine ⟨fun e => by omega,fun e => by omega,fun _ => sh _ _ ?_⟩
    cases side <;> simp only [Bool.cond_true,Bool.cond_false,ite_true,Bool.false_eq_true,ite_false] at b ⊢ <;>
      unfold Nat.blt at b <;> have := Nat.le_of_ble_eq_true b <;> omega

end WordAnt.Discount

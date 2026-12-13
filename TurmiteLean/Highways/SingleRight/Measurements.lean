import TurmiteLean.Highways.SingleRight.Classification

/-!
# Checking measured entrance colours in the kernel

A reading records a pose, a list of physical old colours and absence of
other paint on the specified rays. The hypothesis about the blank orbit
does not mention the split, any period, or the behaviour after this time.
-/

namespace TurmiteLean.Highways.SingleRight.Compression

structure Reading where
  n : Nat
  time : Nat
  frame : Frame
  heading : Side
  other : Bool
  colours : List Nat
  a : Nat
  b : Nat
  c : Nat
  A : Nat
  B : Nat
  C : Nat
  period : Nat
  drift : Cell

namespace Reading

variable (w : Reading)

def MatchesAt (s : State) (cells : List Cell) (region : Cell → Prop) : Prop :=
  s.cell = w.frame.base ∧ s.heading = w.heading ∧
    cells.map (fun p => s.symbols (w.frame.place p)) = w.colours ∧
    ∀ p, region p → p ∉ cells → s.symbols (w.frame.place p) = 0

def Recorded : Prop :=
  let s := orbit (word (w.n-2)) w.time
  if w.other then w.MatchesAt s Second.area Second.zone else w.MatchesAt s patch Front

def test : Bool :=
  let m := w.n-2
  decide (w.n ≥ 7 ∧ w.other = exceptional w.n ∧ w.period = predicted w.n ∧ w.drift = twice w.frame.unit) &&
  if w.other then
    if h : w.a+w.A+3=m ∧ w.b+w.B+2=m ∧ w.c+w.C=m then
      let d : Second.Split m := ⟨w.a,w.b,w.c,w.A,w.B,w.C,h.1,h.2.1,h.2.2⟩
      decide (w.heading = w.frame.dir .east) &&
        (w.colours == Second.area.map (Second.paint d))
    else false
  else
    if h : w.a+w.A=m ∧ w.b+w.B+2=m ∧ w.c+w.C+4=m then
      let d : Split m := ⟨w.a,w.b,w.c,w.A,w.B,w.C,h.1,h.2.1,h.2.2⟩
      decide (w.heading = w.frame.dir .west ∧ (w.a ≠ w.A ∨ w.b ≠ w.B ∨ w.c ≠ w.C)) &&
        (w.colours == patch.map (paint d))
    else false

private theorem base_eq (F : Frame) : F.base = F.place (0,0) := by
  cases F with | mk b n => cases n <;> simp [Frame.place]

theorem sound (ok : w.test = true) (obs : w.Recorded) :
    w.period = predicted w.n ∧
    Highway (fun i => orbit (word (w.n-2)) (w.time+i)) w.period w.drift := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hn,how,hp,hd⟩,ok⟩ := ok
  refine ⟨hp,?_⟩
  rw [hd]
  unfold Recorded at obs
  dsimp only at obs
  split at ok
  · rename_i yes
    rw [ite_eq_left yes] at obs
    obtain ⟨cell,heading,colours,clear⟩ := obs
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      let d : Second.Split (w.n-2) := ⟨w.a,w.b,w.c,w.A,w.B,w.C,h.1,h.2.1,h.2.2⟩
      obtain ⟨face,hmap⟩ := ok
      have he : Second.Entry d w.frame (orbit (word (w.n-2)) w.time) := by
        refine ⟨cell.trans (base_eq _),heading.trans face,?_⟩
        intro p hz
        by_cases a : p ∈ Second.area
        · have val := List.map_inj_left.mp (colours.trans hmap) p a
          simpa only [Second.seed,a,↓reduceIte,d] using val
        · simp [clear p hz a,Second.seed,a]
      have hh := Second.from_blank w.time he
      rw [show w.n-2+2=w.n by omega] at hh
      rw [hp,predicted,← how,ite_eq_left yes]
      exact hh
    · contradiction
  · rename_i no
    rw [ite_eq_right no] at obs
    obtain ⟨cell,heading,colours,clear⟩ := obs
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      let d : Split (w.n-2) := ⟨w.a,w.b,w.c,w.A,w.B,w.C,h.1,h.2.1,h.2.2⟩
      obtain ⟨⟨face,diff⟩,hmap⟩ := ok
      have he : Entry d w.frame (orbit (word (w.n-2)) w.time) := by
        refine ⟨cell.trans (base_eq _),heading.trans face,?_⟩
        intro p hz
        by_cases a : p ∈ patch
        · have val := List.map_inj_left.mp (colours.trans hmap) p a
          simpa only [seed,a,↓reduceIte,d] using val
        · simp [clear p hz a,seed,a]
      have ne : d ≠ d.flip := by
        intro eq
        rcases diff with a | b | c
        · exact a (congrArg Split.a eq)
        · exact b (congrArg Split.b eq)
        · exact c (congrArg Split.c eq)
      rw [hp,predicted,← how,ite_eq_right no]
      exact from_blank w.n w.time (by omega) d w.frame he ne
    · contradiction

end Reading

def checkRows : Nat → List Reading → Bool
  | n, [] => n == 690
  | n, w::ws => w.n == n && w.test && checkRows (n+1) ws

/-- Split kernel computation into small consecutive ranges. -/
def checkPart (stop : Nat) : Nat → List Reading → Bool
  | n, [] => n == stop
  | n, w::ws => w.n == n && w.test && checkPart stop (n+1) ws

theorem joinRows {stop start : Nat} {xs ys : List Reading}
    (h : checkPart stop start xs = true) (t : checkRows stop ys = true) :
    checkRows start (xs ++ ys) = true := by
  induction xs generalizing start with
  | nil =>
    simp only [checkPart, beq_iff_eq] at h
    subst start
    exact t
  | cons w ws ih =>
    simp only [checkPart,Bool.and_eq_true] at h
    simp only [List.cons_append,checkRows,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem checkRows_sound {start : Nat} {ws : List Reading}
    (ok : checkRows start ws = true) (obs : ∀ w ∈ ws, w.Recorded)
    (n : Nat) (lo : start ≤ n) (hi : n < 690) :
    HasPeriod (n-2) (predicted n) := by
  induction ws generalizing start with
  | nil => simp [checkRows] at ok; omega
  | cons w ws ih =>
    simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at ok
    by_cases h : start = n
    · rw [← h,← ok.1.1]
      obtain ⟨hp,hh⟩ := w.sound ok.1.2 (obs w (by simp))
      rw [← hp]
      exact ⟨_,_,hh⟩
    · exact ih ok.2 (fun r a => obs r (List.mem_cons_of_mem _ a)) (by omega)

theorem measured_classification {ws : List Reading} (ok : checkRows 7 ws = true)
    (obs : ∀ w ∈ ws, w.Recorded) (large : TailCertificate)
    (n : Nat) (hn : 7 ≤ n) : HasPeriod (n-2) (predicted n) := by
  by_cases h : n < 690
  · exact checkRows_sound ok obs n hn h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have he : exceptional (690+k) = false := by simp [exceptional]; omega
  rw [show 690+k-2 = 688+k by omega]
  simp only [predicted,he,Bool.false_eq_true,↓reduceIte]
  exact ⟨_,_,tail large k⟩

end TurmiteLean.Highways.SingleRight.Compression

import TurmiteLean.Highways.SingleRight.PairSound
import TurmiteLean.Highways.SingleRight.Horizontal

/-!
# Certify an entire finite interval from two synchronised runs

A family supplies its two endpoint profiles and a candidate split at every
intermediate length. The test compares distances to the next R, including
the wrap state, using integer weights. The shape need not be given by
a polynomial. The kernel checks the finite patch and the entire front.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

open Compression

structure Family where
  m : Nat
  width : Nat
  frame : Frame
  clock : Nat → Nat
  shape : (j : Nat) → Split (m+j)

namespace Family

variable (f : Family)

def target (j : Nat) (p : Cell) : Nat :=
  distance (f.m+j) ((seed (f.shape j)).symbols p)

def agrees (j a b c : Nat) : Bool :=
  decide (f.width*c = (f.width-j)*a + j*b)

def check : Bool :=
  decide (0 < f.width ∧ f.m+f.width+1 < 4096) &&
  (List.range (f.width+1)).all (fun j =>
    decide ((f.shape j).a ≠ (f.shape j).A ∨ (f.shape j).b ≠ (f.shape j).B ∨
      (f.shape j).c ≠ (f.shape j).C) &&
    f.agrees j (f.clock 0) (f.clock f.width) (f.clock j) &&
    patch.all (fun p => f.agrees j (f.target 0 p) (f.target f.width p) (f.target j p)))

theorem data {j : Nat} (good : f.check = true) (le : j ≤ f.width) :
    ∃ w : Weights, Range w f.m (f.m+f.width) (f.m+j) ∧
      Mix w (f.clock 0) (f.clock f.width) (f.clock j) ∧
      (f.shape j ≠ (f.shape j).flip) ∧
      ∀ p, Mix w (f.target 0 p) (f.target f.width p) (f.target j p) := by
  simp only [check,agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨pos,lim⟩,all⟩ := good
  obtain ⟨⟨diff,time⟩,inside⟩ := all j (List.mem_range.mpr (by omega))
  let w : Weights := ⟨f.width-j,j,by omega⟩
  have line : Mix w f.m (f.m+f.width) (f.m+j) := by
    simp only [Mix,w,show f.width-j+j=f.width by omega,Nat.mul_add,
      Nat.mul_comm j f.width, Nat.sub_mul]
    have := Nat.mul_le_mul_right f.m le
    omega
  refine ⟨w,⟨by omega,lim,by omega,line⟩,?_,?_,?_⟩
  · simpa only [Mix,w,show f.width-j+j=f.width by omega] using time
  · intro eq
    rcases diff with h | h | h
    · exact h (congrArg Split.a eq)
    · exact h (congrArg Split.b eq)
    · exact h (congrArg Split.c eq)
  · intro p
    by_cases mem : p ∈ patch
    · simpa only [Mix,w,show f.width-j+j=f.width by omega] using inside p mem
    have e (i : Nat) : f.target i p = f.m+i := by simp [target,seed,mem,distance]
    rw [e,e,e]
    exact line

def sample (o span j : Nat) (z : Grid) : Bool :=
  let s := decode (f.m+j) o z
  let ref := seed (f.shape j)
  decide (z.clock = f.clock j ∧ s.cell = f.frame.place ref.cell ∧ s.heading = f.frame.dir ref.heading) &&
  Horizontal.enough z f.frame o span && (strip span).all (fun p =>
    decide (Front p → s.symbols (f.frame.place p) = ref.symbols p))

variable {o span j : Nat} {z : Grid}

theorem sampled (len : 5 ≤ span) (ok : f.sample o span j z = true) :
    z.clock = f.clock j ∧ Entry (f.shape j) f.frame (decode (f.m+j) o z) := by
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨t,p,h⟩,wide⟩,all⟩ := ok
  refine ⟨t,p,h,?_⟩
  intro a ha
  by_cases mem : a ∈ strip span
  · exact all a mem ha
  have b : band a := by unfold band; unfold Front at ha; omega
  have short : ∀ x ∈ patch, x.1 ≤ 5 := by decide
  have out : a ∉ patch := by
    intro e
    exact mem (inside_strip b (by have := short _ e; omega))
  rw [(legal (f.shape j)).2 _ out]
  exact Horizontal.far b wide mem _

theorem measured (e : Entry (f.shape j) f.frame (decode (f.m+j) o z))
    (v : Valid (f.m+j) o z) (p : Cell) (hp : Front p) :
    dist (f.m+j) o z (f.frame.place p) = f.target j p := by
  rw [target,← e.tape _ hp]
  exact (invert (v _)).symm

def accept (o span : Nat) (s : Pair) :=
  let t := stop f.m (f.m+f.width) s
  t.agree && t.lo.ok && t.hi.ok && f.sample o span 0 t.lo &&
    f.sample o span f.width t.hi

theorem confirm (o span rights : Nat) {s : Pair} (len : 5 ≤ span)
    (good : f.check = true) (cert : many f.m (f.m+f.width) rights (origin o) = s)
    (ok : f.accept o span s = true) (j : Nat) (le : j ≤ f.width) :
    Highway (fun i => orbit (word (f.m+j)) (f.clock j+i))
      (56*(f.m+j+2)-52) (twice f.frame.unit) := by
  obtain ⟨w,bounds,times,ne,targets⟩ := f.data good le
  simp only [accept,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨guard,lo⟩,hi⟩,l⟩,r⟩ := ok
  obtain ⟨a,b,z,c,g⟩ := replay bounds cert ⟨guard,lo,hi⟩
  obtain ⟨ta,ea⟩ := f.sampled len l
  obtain ⟨tb,eb⟩ := f.sampled len r
  have tm := g.time
  rw [ta,tb] at tm
  have time := tm.unique times
  have entry : Entry (f.shape j) f.frame (decode (f.m+j) o z) := by
    constructor
    · change corner z o z.h = _
      rw [← g.right.head,← g.right.corner_eq]
      exact ea.cell
    · exact g.right.head.symm.trans ea.heading
    · intro p hp
      have u := g.cells (f.frame.place p)
      have da := f.measured ea a.valid p hp
      have db := f.measured eb b.valid p hp
      simp only [Nat.add_zero] at da
      rw [da,db] at u
      change colour (f.m+j) (dist (f.m+j) o z (f.frame.place p)) = _
      rw [u.unique (targets p),target]
      have v := (legal (f.shape j)).1 p
      rw [word_length] at v
      exact invert' v
  rw [orbit_tail,← time,c.orbit_eq]
  exact least_period entry ne

end Family

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval

import TurmiteLean.Parity.LevelCarry

/-! Read the last opening from a physical trace. Only its lap parity
and the support of the first lap that reaches the site again are
needed to decide a carried match. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

open Excursion

theorem empty_iff (σ : SymbolField) (a n : Nat) (c : Cell) :
    exits c (trace σ a n) = [] ↔
      ∀ t, a ≤ t → t < a+n → (W σ t).cell ≠ c := by
  induction n generalizing a with
  | zero => simp [exits,trace]; omega
  | succ n ih =>
    by_cases h : (W σ a).cell = c
    · have z : ¬ ∀ t, a ≤ t → t < a+(n+1) → (W σ t).cell ≠ c :=
        fun bad => bad a (by omega) (by omega) h
      simp [exits,trace,h,z]
    · rw [show exits c (trace σ a (n+1)) = exits c (trace σ (a+1) n) by simp [exits,trace,h],
          ih (a+1)]
      constructor
      · intro all t lo hi
        by_cases e : t = a
        · exact e ▸ h
        · exact all t (by omega) (by omega)
      · intro all t lo hi
        exact all t (by omega) (by omega)

def Opening (σ : SymbolField) (a n : Nat) (c : Cell) (v : Int) (t : Nat) : Prop :=
  a ≤ t ∧ t < a+n ∧ (W σ t).cell = c ∧ parity ((W σ t).symbols c) = 0 ∧
    directionSign (exitSide (W σ t)) = v ∧
    ∀ u, t < u → u < a+n → (W σ u).cell ≠ c

private theorem shift (s : Symbol) (d e : Side) (ds : List Side) :
    pending s (d::e::ds) = pending (s+1) (e::ds) := by
  have flip : parity (s+1) = 0 ↔ parity s ≠ 0 := by revert s; decide
  by_cases h : parity s = 0 <;> simp [pending,flip,h,leftover]

theorem pending_iff (σ : SymbolField) (a n : Nat) (c : Cell) (v : Int) :
    pending ((W σ a).symbols c) (exits c (trace σ a n)) = some v ↔
      ∃ t, Opening σ a n c v t := by
  induction n generalizing a with
  | zero => simp [exits,trace,pending,leftover,Opening]; omega
  | succ n ih =>
    by_cases here : (W σ a).cell = c
    · have head : exits c (trace σ a (n+1)) =
          exitSide (W σ a) :: exits c (trace σ (a+1) n) := by simp [trace,exits,here]
      have tick : (W σ (a+1)).symbols c = (W σ a).symbols c + 1 := by
        change (if c = (W σ a).cell then _ else _) = _
        rw [ite_eq_left here.symm]
        rfl
      rw [head]
      cases rest : exits c (trace σ (a+1) n) with
      | nil =>
        have none := (empty_iff σ (a+1) n c).mp rest
        have lone : pending ((W σ a).symbols c) [exitSide (W σ a)] = some v ↔
            parity ((W σ a).symbols c) = 0 ∧ directionSign (exitSide (W σ a)) = v := by
          unfold pending
          split <;> simp_all only [leftover,List.drop_succ_cons,List.drop_zero,
            Option.some.injEq,reduceCtorEq,true_and,false_and]
        rw [lone]
        constructor
        · rintro ⟨even,sign⟩
          exact ⟨a,by omega,by omega,here,even,sign,fun u lo hi => none u lo (by omega)⟩
        · rintro ⟨t,lo,hi,h,ev,eq,_⟩
          have : t = a := by
            apply Classical.byContradiction
            intro ne
            exact none t (by omega) (by omega) h
          subst t
          exact ⟨ev,eq⟩
      | cons e ds =>
        rw [shift,← tick,← rest,ih]
        have hit := mt (empty_iff σ (a+1) n c).mpr (by simp [rest])
        unfold Opening
        constructor
        · rintro ⟨t,lo,hi,h,ev,sg,gap⟩
          exact ⟨t,by omega,by omega,h,ev,sg,fun u l r => gap u l (by omega)⟩
        · rintro ⟨t,lo,hi,h,ev,sg,gap⟩
          have ne : t ≠ a := by
            rintro rfl
            exact hit (fun u l r => gap u l (by omega))
          exact ⟨t,by omega,by omega,h,ev,sg,fun u l r => gap u l (by omega)⟩
    · have still : (W σ (a+1)).symbols c = (W σ a).symbols c := by
        change (if c = (W σ a).cell then _ else _) = _
        rw [ite_eq_right (Ne.symm here)]
        rfl
      rw [show exits c (trace σ a (n+1)) = exits c (trace σ (a+1) n) by simp [exits,trace,here],
          ← still,ih]
      unfold Opening
      constructor
      · rintro ⟨t,lo,hi,h,ev,sg,gap⟩
        exact ⟨t,by omega,by omega,h,ev,sg,fun u l r => gap u l (by omega)⟩
      · rintro ⟨t,lo,hi,h,ev,sg,gap⟩
        have ne : t ≠ a := fun eq => here (eq ▸ h)
        exact ⟨t,by omega,by omega,h,ev,sg,fun u l r => gap u l (by omega)⟩

theorem first_read (σ : SymbolField) (a n : Nat) (c : Cell)
    (hit : exits c (trace σ a n) ≠ []) :
    ∃ t, a ≤ t ∧ t < a+n ∧ (W σ t).cell = c ∧
      (∀ u, a ≤ u → u < t → (W σ u).cell ≠ c) ∧
      (exits c (trace σ a n)).head? = some (exitSide (W σ t)) := by
  induction n generalizing a with
  | zero => simp [trace,exits] at hit
  | succ n ih =>
    by_cases here : (W σ a).cell = c
    · exact ⟨a,by omega,by omega,here,by intros; omega,by simp [trace,exits,here]⟩
    · have eq : exits c (trace σ a (n+1)) = exits c (trace σ (a+1) n) := by
        simp [trace,exits,here]
      rw [eq] at hit ⊢
      obtain ⟨t,lo,hi,h,none,hd⟩ := ih (a+1) hit
      refine ⟨t,by omega,by omega,h,?_,hd⟩
      intro u l r
      by_cases hu : u = a
      · exact hu ▸ here
      · exact none u (by omega) r

/-- The closure need only be a fragment in lap j. -/
def Within (σ : SymbolField) (hb : BlockAligned σ) (s n j : Nat) :=
  returnTime σ hb.finiteRotorSupport j ≤ s ∧
  s+n ≤ returnTime σ hb.finiteRotorSupport (j+1)

theorem index_of_within (σ : SymbolField) (hb : BlockAligned σ) (s n j t : Nat)
    (piece : Within σ hb s n j) (lo : s ≤ t) (hi : t < s+n) : lapIndex σ hb t = j := by
  let i := lapIndex σ hb t
  let T := returnTime σ hb.finiteRotorSupport
  have band : T i ≤ t ∧ t < T (i+1) := (clock_in_lap σ hb t).choose_spec
  have reach : T j ≤ s ∧ s+n ≤ T (j+1) := piece
  have mono (a b : Nat) (ab : a ≤ b) : T a ≤ T b := by
    rcases Nat.eq_or_lt_of_le ab with e|l
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (returnTime_lt_of_lt σ hb.finiteRotorSupport l)
  change i = j
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := mono (i+1) j lt
    omega
  · exact eq
  · have := mono (j+1) i gt
    omega

/-- No exit direction from the closing piece is used in this test. -/
def Eligible (σ : SymbolField) (hb : BlockAligned σ) (a n j : Nat) (c : Cell) (v : Int) :=
  ∃ u, Opening σ a n c v u ∧ lapIndex σ hb u % 2 ≠ j % 2

def Release (σ : SymbolField) (hb : BlockAligned σ) (a n m l j : Nat) (c : Cell) (v : Int) :=
  Eligible σ hb a n j c v ∧ exits c (trace σ (a+n) m) = [] ∧
    exits c (trace σ (a+n+m) l) ≠ []

theorem closing_sign (σ : SymbolField) (hb : BlockAligned σ)
    (a n m l j : Nat) (c : Cell) (v : Int) (piece : Within σ hb (a+n+m) l j)
    (skip : exits c (trace σ (a+n) m) = [])
    (hit : exits c (trace σ (a+n+m) l) ≠ [])
    (u : Nat) (opening : Opening σ a n c v u) :
    (exits c (trace σ (a+n+m) l)).head?.map directionSign = some v ↔
      lapIndex σ hb u % 2 ≠ j % 2 := by
  obtain ⟨_,hi,old,phase,sign,last⟩ := opening
  obtain ⟨t,lo,stop,now,first,head⟩ := first_read σ _ _ c hit
  have none := (empty_iff σ _ _ c).mp skip
  have next : ∀ s, u < s → s < t → (W σ s).cell ≠ (W σ u).cell := by
    rw [old]
    intro s left right
    by_cases h : s < a+n
    · exact last s left h
    by_cases h' : s < a+n+m
    · exact none s (by omega) h'
    · exact first s (by omega) right
  have law := aligned_pair_law σ hb u t (by omega) (now.trans old.symm) next (by rw [old]; exact phase)
  rw [index_of_within σ hb _ _ j t piece lo stop] at law
  have diff (d : Side) : directionSign d.opposite ≠ directionSign d := by cases d <;> decide
  rw [head,Option.map_some,law,← sign]
  by_cases eq : lapIndex σ hb u % 2 = j % 2 <;> simp [eq,diff]

theorem release_iff (σ : SymbolField) (hb : BlockAligned σ)
    (a n m l j : Nat) (k : LineKey) (c : Cell) (piece : Within σ hb (a+n+m) l j) :
    carriedAt (W σ a).symbols k (trace σ a n) (trace σ (a+n) m)
      (trace σ (a+n+m) l) c = 1 ↔ Release σ hb a n m l j c (outsideSign k) := by
  by_cases skip : exits c (trace σ (a+n) m) = []
  · by_cases hit : exits c (trace σ (a+n+m) l) = []
    · simp [carriedAt,matchAt,meets,Release,skip,hit]
    · simp [carriedAt,skip,matchAt,meets,Release,hit,-Option.map_eq_some_iff]
      rw [pending_iff]
      constructor
      · rintro ⟨⟨u,op⟩,hd⟩
        exact ⟨u,op,(closing_sign σ hb _ _ _ _ _ _ _ piece skip hit u op).mp hd⟩
      · rintro ⟨u,op,odd⟩
        exact ⟨⟨u,op⟩,(closing_sign σ hb _ _ _ _ _ _ _ piece skip hit u op).mpr odd⟩
  · simp [carriedAt,Release,skip]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

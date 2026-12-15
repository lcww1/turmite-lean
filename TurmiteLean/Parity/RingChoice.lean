import TurmiteLean.Parity.RingTurns

/-! Two possible trips per site, at most two uses of each trip in
the options. Contracting the first pair preserves these capacities. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

abbrev Options := Nat × Nat

def slots (ps : List Options) := ps.flatMap fun p => [p.1,p.2]

inductive Select : List Options → List Nat → Prop
  | nil : Select [] []
  | cons {p : Options} {x : Nat} {ps xs} (choice : x = p.1 ∨ x = p.2)
      (tail : Select ps xs) : Select (p::ps) (x::xs)

private def merge (a b c : Nat) := if c = b then a else c

private def contract (a b : Nat) (p : Options) : Options :=
  (merge a b p.1,merge a b p.2)

private theorem count_merge (a b z : Nat) (xs : List Nat) :
    ((xs.map (merge a b)).count z) =
      if z = a then (if a = b then xs.count a else xs.count a + xs.count b)
      else if z = b then 0 else xs.count z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.count_cons,ih]
    simp only [List.count_cons,merge,beq_iff_eq]
    split <;> split <;> grind

private theorem contract_ok (a b : Nat) (ps : List Options)
    (lim : ∀ z, (slots ((a,b)::ps)).count z ≤ 2) :
    ∀ z, (slots (ps.map (contract a b))).count z ≤ 2 := by
  intro z
  have eq : slots (ps.map (contract a b)) = (slots ps).map (merge a b) := by
    clear lim
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [slots,contract] at ih ⊢; exact ih
  rw [eq,count_merge]
  have atA := lim a
  have atB := lim b
  have atZ := lim z
  simp only [slots,List.flatMap_cons,List.cons_append,List.nil_append,List.count_cons,beq_iff_eq]
    at atA atB atZ ⊢
  split <;> split <;> grind

private theorem lift_choices (a b : Nat) (ps : List Options) (ys : List Nat)
    (sel : Select (ps.map (contract a b)) ys) :
    ∃ xs, Select ps xs ∧ xs.map (merge a b) = ys := by
  induction ps generalizing ys with
  | nil => cases sel; exact ⟨[],.nil,rfl⟩
  | cons p ps ih =>
    cases sel with
    | cons head tail =>
      obtain ⟨xs,h,rfl⟩ := ih _ tail
      rcases head with h1|h2
      · exact ⟨p.1::xs,.cons (.inl rfl) h,by rw [h1]; rfl⟩
      · exact ⟨p.2::xs,.cons (.inr rfl) h,by rw [h2]; rfl⟩

private theorem unmap (a b : Nat) (xs : List Nat) (nd : (xs.map (merge a b)).Nodup) :
    xs.Nodup ∧ (a ≠ b → a ∉ xs ∨ b ∉ xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨unique,avoid⟩ := ih tail
    have miss (y : Nat) (m : merge a b y = merge a b x) : y ∉ xs :=
      fun mem => fresh (List.mem_map.mpr ⟨y,mem,m⟩)
    refine ⟨List.nodup_cons.mpr ⟨miss x rfl,unique⟩,?_⟩
    intro ab
    have one := avoid ab
    by_cases u : a = x
    · subst x
      have := miss b (by simp [merge])
      exact .inr (by simp [Ne.symm ab,this])
    by_cases v : b = x
    · subst x
      exact .inl (by simp [u,miss a (by simp [merge])])
    simpa [u,v] using one

private theorem many {a : Nat} {xs : List Nat} (mem : a ∈ xs) :
    0 < xs.count a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.count_cons]
    rcases List.mem_cons.mp mem with rfl|inTail
    · simp
    · have := ih inTail
      omega

theorem Select.subset {ps : List Options} {xs : List Nat} (h : Select ps xs) :
    xs ⊆ slots ps := by
  induction h with
  | nil => exact fun _ h => h
  | @cons p x ps xs choice _ ih =>
    intro y hy
    change y ∈ p.1::p.2::slots ps
    rcases List.mem_cons.mp hy with e|m
    · subst y; simp; grind
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih m))

/-- Each trip can appear in at most two endpoint slots. The theorem
also permits two identical slots owned by a single site. -/
theorem choose (ps : List Options) (lim : ∀ z, (slots ps).count z ≤ 2) :
    ∃ xs, Select ps xs ∧ xs.Nodup := by
  suffices ∀ n : Nat, ∀ qs : List Options, qs.length ≤ n → (∀ z, (slots qs).count z ≤ 2) →
      ∃ xs, Select qs xs ∧ xs.Nodup from this ps.length ps (Nat.le_refl _) lim
  intro n
  induction n with
  | zero =>
    intro qs h _
    cases qs with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons => simp at h
  | succ n ih =>
    rintro (_|⟨⟨a,b⟩,qs⟩) len bound
    · exact ⟨[],.nil,by simp⟩
    obtain ⟨ys,pick,nd⟩ := ih (qs.map (contract a b)) (by simpa using len) (contract_ok a b qs bound)
    obtain ⟨xs,take,eq⟩ := lift_choices a b qs ys pick
    rw [← eq] at nd
    obtain ⟨uniq,free⟩ := unmap a b xs nd
    have vacant : a ∉ xs ∨ b ∉ xs := by
      by_cases h : a = b
      · subst b
        left
        intro ha
        have pos := many (take.subset ha)
        have le : (slots qs).count a + 2 ≤ 2 := by
          simpa [slots,List.count_cons,Nat.add_assoc] using bound a
        omega
      exact free h
    rcases vacant with ha|hb
    · exact ⟨a::xs,.cons (.inl rfl) take,List.nodup_cons.mpr ⟨ha,uniq⟩⟩
    · exact ⟨b::xs,.cons (.inr rfl) take,List.nodup_cons.mpr ⟨hb,uniq⟩⟩

theorem Select.size {ps : List Options} {xs : List Nat} (h : Select ps xs) :
    xs.length = ps.length := by induction h <;> simp_all

/-- A row records the destination and two distinct trip clocks. -/
abbrev Row := Cell × Options

def Valid (R : Nat → Cell → Prop) (r : Row) :=
  r.2.1 ≠ r.2.2 ∧ R r.2.1 r.1 ∧ R r.2.2 r.1

def TwoEnds (R : Nat → Cell → Prop) :=
  ∀ t, ∃ x y, ∀ z, R t z → z = x ∨ z = y

private theorem cap (R : Nat → Cell → Prop) (rs : List Row)
    (ok : ∀ r ∈ rs, Valid R r) (t : Nat) (x y : Cell)
    (ends : ∀ z, R t z → z = x ∨ z = y) :
    (slots (rs.map Prod.snd)).count t ≤
      (rs.map Prod.fst).count x + (rs.map Prod.fst).count y := by
  induction rs with
  | nil => simp [slots]
  | cons r rs ih =>
    have tail := ih (fun _ h => ok _ (List.mem_cons_of_mem r h))
    obtain ⟨ne,u,v⟩ := ok r (by simp)
    have a : r.2.1 = t → r.1 = x ∨ r.1 = y := fun e => ends r.1 (e ▸ u)
    have b : r.2.2 = t → r.1 = x ∨ r.1 = y := fun e => ends r.1 (e ▸ v)
    simp only [List.map_cons,slots,List.flatMap_cons,List.cons_append,List.nil_append,
      List.count_cons,beq_iff_eq] at tail ⊢
    grind

private theorem single (cs : List Cell) (x : Cell) (nd : cs.Nodup) : cs.count x ≤ 1 := by
  by_cases mem : x ∈ cs
  · exact Nat.le_of_eq (once nd mem)
  · simp [List.count_eq_zero_of_not_mem mem]

/-- An actual injection of named sites into trip starts. -/
theorem assign (R : Nat → Cell → Prop) (two : TwoEnds R) (rs : List Row)
    (nd : (rs.map Prod.fst).Nodup) (ok : ∀ r ∈ rs, Valid R r) :
    ∃ xs, Select (rs.map Prod.snd) xs ∧ xs.Nodup ∧ xs.length = rs.length := by
  have lim (t : Nat) : (slots (rs.map Prod.snd)).count t ≤ 2 := by
    obtain ⟨x,y,h⟩ := two t
    exact Nat.le_trans (cap R rs ok t x y h) (Nat.add_le_add (single _ x nd) (single _ y nd))
  obtain ⟨xs,pick,fresh⟩ := choose _ lim
  exact ⟨xs,pick,fresh,by rw [pick.size,List.length_map]⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

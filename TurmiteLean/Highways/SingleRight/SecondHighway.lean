import TurmiteLean.Highways.SingleRight.SecondCertificate

/-!
# Leastness, propagation and blank entrance for the 29-right-turn block

All three sums cannot be even at once. Thus a half-length period is
impossible for every legal split, regardless of the parity of the rule.
-/

namespace TurmiteLean.Highways.SingleRight.Second

variable {m : Nat} {s : State} {F : Frame} {d : Split m}

def Entry (d : Split m) (F : Frame) (s : State) : Prop := Matches F s (seed d) zone

theorem seed_entry (d : Split m) : Entry d origin (seed d) := by
  refine ⟨rfl,rfl,?_⟩
  intro p _
  simp [Frame.place, origin]

/-- One block, including agreement on all future translates of the area. -/
theorem propagate (h : Entry d F s) :
    Entry d.flip F.next (run m s (time d)) ∧ trace m s (time d) = block d := by
  obtain ⟨f,t,overlap⟩ := execute d
  obtain ⟨hm,ht⟩ := Matches.follow h (m := m) (block d).length
    (fun j hj => inside _ (t.inside j hj))
  rw [t.finish] at hm
  refine ⟨⟨?_,hm.heading,?_⟩, ht.trans t.turns⟩
  · rw [Frame.place_next]
    exact hm.cell
  · intro p hp
    rw [Frame.place_next]
    refine (hm.tape _ (forward hp)).trans ?_
    change f (diag p) = _
    by_cases hmem : p ∈ area
    · exact overlap p hmem
    have hn := outside hp hmem
    have eq := unchanged m (seed d) _ t.inside (diag p) hn
    rw [t.finish] at eq
    exact eq.trans (by simp [seed, hn, hmem])

theorem seed_front (d : Split m) (i : Nat) : zone (run m (seed d) i).cell := by
  induction i using Nat.strongRecOn generalizing d with
  | ind i ih =>
    by_cases h : i < time d
    · obtain ⟨_,t,_⟩ := execute d
      exact inside _ (t.inside i h)
    have pos : 0 < time d := by rw [time_eq]; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have e := (propagate (seed_entry d)).1
    have a := (Matches.follow e (m := m) j
      (fun u hu => ih u (by omega) d.flip)).1
    rw [run_add,a.cell,Frame.place_next]
    simpa [origin, Frame.place] using forward (ih j (by omega) d.flip)

/-- All future poses and read symbols agree, even with arbitrary paint behind. -/
theorem follow_forever (h : Entry d F s) (i : Nat) :
    Matches F (run m s i) (run m (seed d) i) zone ∧
      (run m s i).read = (run m (seed d) i).read := by
  have a := (Matches.follow h (m := m) i (fun j _ => seed_front d j)).1
  exact ⟨a,a.read (seed_front d i)⟩


theorem block_rights (d : Split m) : (block d).count true = 29 := by
  simp [block, gaps, encode, List.count_append, List.count_replicate]

theorem block_injective {d e : Split m} (h : block d = block e) : d = e := by
  have eq := encode_injective (ks := gaps d) (ls := gaps e) h
  cases d
  cases e
  simp [gaps] at eq
  congr 1 <;> omega

theorem half_iff (d : Split m) :
    (∃ v, block d ++ block d.flip = v ++ v) ↔ d = d.flip := by
  constructor
  · rintro ⟨v,hv⟩
    have hc := congrArg (List.count true) hv
    simp only [List.count_append, block_rights] at hc
    have hn : v.count true = 29 := by omega
    have hf : ∃ b, block d.flip = true :: b := by
      simp [block, gaps, encode]
    obtain ⟨b,hb⟩ := hf
    have hfirst : (block d ++ block d.flip).head? = some true := by
      simp [block, gaps, encode]
    rw [hv] at hfirst
    obtain ⟨u,hu⟩ : ∃ u, v = true :: u := by
      cases v with
      | nil => contradiction
      | cons a u => exact ⟨u, by simp at hfirst; rw [hfirst]⟩
    have eq : block d ++ true :: b = v ++ true :: u := by rw [← hb, ← hu, hv]
    have he := cut eq (by rw [hn, block_rights])
    rw [← he] at hv
    exact block_injective (List.append_cancel_left hv).symm
  · intro h
    exact ⟨block d, by rw [← h]⟩


/-- In one block the complementary split takes over. In two blocks
the entrance data recur exactly, in the twice-translated frame. -/
theorem double_entry (h : Entry d F s) :
    Entry d F.next.next (run m s (time d + time d.flip)) ∧
    trace m s (time d + time d.flip) = block d ++ block d.flip := by
  obtain ⟨h₁,t₁⟩ := propagate h
  obtain ⟨h₂,t₂⟩ := propagate h₁
  rw [run_add, trace_add, t₁, t₂]
  exact ⟨h₂,rfl⟩

theorem double_events (h : Entry d F s) :
    Events (run m s) (time d + time d.flip) (twice F.unit) := by
  have hc := (double_entry h).1
  have a := follow_forever h
  have b := follow_forever hc
  constructor
  · intro i _
    rw [Nat.add_comm i, run_add, (b i).1.cell, (a i).1.cell, Frame.advance, Frame.advance]
    change (_,_) = shift _ (shift F.unit F.unit)
    simp [shift, Frame.unit, Frame.next, Int.add_assoc]
  · intro i
    rw [Nat.add_comm i, run_add, (b i).1.heading, (a i).1.heading]
    rfl
  · intro i
    rw [Nat.add_comm i, run_add, (b i).2, (a i).2]

theorem two_blocks (h : Entry d F s) :
    Highway (run m s) (time d + time d.flip) (twice F.unit) := by
  have pos : 0 < time d + time d.flip := by rw [time_eq]; omega
  have dx : (twice F.unit).1 = 2 ∨ (twice F.unit).1 = -2 := by
    cases F with | mk base u => cases u <;> first | exact Or.inl rfl | exact Or.inr rfl
  have ev := double_events h
  refine ⟨pos, fun he => by rw [he] at dx; simp at dx, ev, ?_⟩
  intro start q delta hq path
  have eq := ev.path.extend pos path
  by_cases lt : q < time d + time d.flip
  · have pr := (small_lag ev.path eq hq lt 2 dx (.inr rfl)).2
    apply False.elim
    apply unbalanced d
    apply (half_iff d).mp
    refine ⟨trace m s q, ?_⟩
    rw [← (double_entry h).2, pr, trace_add, trace_shift pos ev eq]
  · omega


theorem least_period (h : Entry d F s) :
    Highway (run m s) (80*(m+2)-68) (twice F.unit) := by
  rw [← period_eq d]
  exact two_blocks h

theorem from_blank (t : Nat) (h : Entry d F (orbit (word m) t)) :
    Highway (fun i => orbit (word m) (t+i)) (80*(m+2)-68) (twice F.unit) := by
  rw [orbit_tail]
  exact least_period h

/-- Any such entry excludes the first formula at *every* eventual onset. -/
theorem excludes_first (t : Nat) (h : Entry d F (orbit (word m) t))
    (start : Nat) (D : Cell) : ¬ PathFrom (orbit (word m)) start (56*(m+2)-52) D := by
  intro other
  have hl := (from_blank t h).least start (56*(m+2)-52) D (by omega)
  have cmp := hl (by
    intro i hi
    dsimp only
    rw [← Nat.add_assoc]
    exact other _ (by omega))
  omega

def checkEntry (d : Split m) (F : Frame) (s : State) (cover : List Cell) : Bool :=
  decide (s.cell = F.place (0,0)) && decide (s.heading = F.dir .east) &&
    (area ++ cover.map F.localCell).all fun p =>
      decide (zone p → s.symbols (F.place p) = (seed d).symbols p)

theorem checkEntry_iff (d : Split m) (F : Frame) (s : State) (cover : List Cell)
    (complete : ∀ z, z ∉ cover → s.symbols z = 0) :
    checkEntry d F s cover = true ↔ Entry d F s := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hc,hh⟩,h⟩
    refine ⟨hc,hh,?_⟩
    intro p hp
    by_cases a : p ∈ area
    · exact h p (List.mem_append_left _ a) hp
    by_cases b : F.place p ∈ cover
    · have mem : p ∈ cover.map F.localCell :=
        List.mem_map.mpr ⟨_, b, F.local_place p⟩
      exact h p (List.mem_append_right _ mem) hp
    simp [complete _ b, seed, a]
  · intro h
    exact ⟨⟨h.cell,h.heading⟩,fun p _ => h.tape p⟩


/-- An unconditional seeded member for every literal length ≥ 5. -/
theorem finite_seed (n : Nat) (hn : 5 ≤ n) :
    ∃ s, (∀ z, s.symbols z < n) ∧ (∀ z, z ∉ area → s.symbols z = 0) ∧
      Highway (run (n-2) s) (80*n-68) (2,2) := by
  let m := n-2
  let e : Split m := ⟨0,0,0,m-3,m-2,m,by omega,by omega,by omega⟩
  have hv (d : Split m) (p : Cell) : (seed d).symbols p < n := by
    have ha := d.aa
    have hb := d.bb
    have hc := d.cc
    change (if p ∈ area then paint d p else 0) < n
    split
    · unfold paint
      split <;> (try unfold predColour) <;> (repeat' split) <;> omega
    · omega
  have hp := least_period (seed_entry e)
  rw [show m+2=n by omega] at hp
  exact ⟨seed e, hv e, fun z hz => by simp [seed,hz], hp⟩

end TurmiteLean.Highways.SingleRight.Second

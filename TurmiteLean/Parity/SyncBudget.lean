import TurmiteLean.Parity.SyncTrip
import TurmiteLean.Parity.SyncMirror

/-! Pool the trip starts reserved for each site. A scheduled crossing
in the interior of a trip can be shared freely as it cannot realise
a leg between the core and ring two. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

abbrev Claim := Cell × List Nat

inductive Evidence (σ : SymbolField) (a n : Nat) : Claim → Prop
  | direct {s z} (leg : near σ a n s z) : Evidence σ a n (z,[s])
  | grid {x d out r z qs}
      (gate : Gate (departureCount σ a n) x d out r z)
      (data : ∀ q ∈ qs, Recorded σ a n x d q)
      (all : Covers (qs.map fun q => q.2.2.2)) :
      Evidence σ a n (z,budget out qs)
  | anchor {x d out r z k q h j}
      (gate : Gate (departureCount σ a n) x d out r z)
      (flat : CoreSide (departureCount σ a n) x d k)
      (rq : Recorded σ a n x d q) (rh : Recorded σ a n x d h) (rj : Recorded σ a n x d j)
      (lo : q.1 < q.2.2.1) (hi : q.2.2.1+3 < q.2.1)
      (step : splitRanks q.2.2.2 h.2.2.2 j.2.2.2) :
      Evidence σ a n (z,budget out [h,j])

variable {σ : SymbolField} {a n : Nat}

theorem Evidence.witness {c : Claim} (use : Evidence σ a n c) :
    ∃ s ∈ c.2, near σ a n s c.1 := by
  cases use with
  | direct leg => exact ⟨_,by simp,leg⟩
  | grid g data all => exact covered g _ data all
  | anchor g flat rq rh rj lo hi step =>
    exact anchored g _ flat _ _ _ rq rh rj lo hi step

inductive Assigned (σ : SymbolField) (a n : Nat) : List Claim → List Nat → Prop
  | nil : Assigned σ a n [] []
  | cons {s c cs xs} (slot : s ∈ c.2) (leg : near σ a n s c.1) (rest : Assigned σ a n cs xs) :
      Assigned σ a n (c::cs) (s::xs)

theorem assign_starts (cs : List Claim) (ok : ∀ c ∈ cs, Evidence σ a n c)
    (nd : (cs.flatMap Prod.snd).Nodup) :
    ∃ xs, Assigned σ a n cs xs ∧ xs.Nodup ∧ xs.length = cs.length ∧ xs ⊆ cs.flatMap Prod.snd := by
  induction cs with
  | nil => exact ⟨[],.nil,by simp,rfl,fun _ h => h⟩
  | cons c cs ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,tail,disjoint⟩ := List.nodup_append.mp nd
    obtain ⟨s,mem,h⟩ := (ok c (by simp)).witness
    obtain ⟨xs,pick,clean,len,sub⟩ := ih (fun _ hc => ok _ (List.mem_cons_of_mem c hc)) tail
    refine ⟨s::xs,.cons mem h pick,List.nodup_cons.mpr ⟨?_,clean⟩,by simp [len],?_⟩
    · exact fun bad => disjoint _ mem _ (sub bad) rfl
    · intro t ht
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp ht with rfl|hu
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (sub hu)

/-- A schedule can pay once per distinct site and use different trips.
Its reserve lists are allowed to contain surplus candidates. -/
theorem area_credit (cs : List Claim) (ok : ∀ c ∈ cs, Evidence σ a n c)
    (sites : (cs.map Prod.fst).Nodup) (fresh : (cs.flatMap Prod.snd).Nodup) :
    (∃ xs, Assigned σ a n cs xs ∧ xs.Nodup ∧ xs.length = cs.length) ∧
      cs.length ≤ (ring σ a n true).length := by
  classical
  obtain ⟨xs,pick,nd,size,_⟩ := assign_starts cs ok fresh
  refine ⟨⟨xs,pick,nd,size⟩,?_⟩
  rw [← List.length_map (f:=Prod.fst) (as:=cs)]
  apply sites.length_le_of_subset
  intro z hz
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hz
  obtain ⟨s,_,leg⟩ := (ok c mem).witness
  have sec : Second (departureCount σ a n) c.1 :=
    (near_terminal leg).elim physical_second physical_second
  exact List.mem_filter.mpr ⟨light σ a n _ sec.1 sec.2.1,by simpa using sec⟩

/-- Physical sufficient condition for the previously defined heavy
demand. U is an independent area allowance, normally the union
of the whole pieces. No overlap correction with U is needed. -/
theorem heavy_square (σ : SymbolField) (hb : BlockAligned σ) (a n U : Nat) (ks : List LineKey) :
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks (lapPartition σ hb a n)
    let H := heavyCost (isLight σ a n) os
    (U < H*H → ∃ cs : List Claim, (∀ c ∈ cs, Evidence σ a n c) ∧
      (cs.map Prod.fst).Nodup ∧ (cs.flatMap Prod.snd).Nodup ∧
      H*H - (ring σ a n false).length ≤ cs.length) →
    H*H ≤ max U ((ring σ a n false).length + (ring σ a n true).length) := by
  intro os H enough
  rcases Nat.lt_or_ge U (H*H) with lt|ge
  · obtain ⟨cs,ok,nd,fresh,need⟩ := enough lt
    have := (area_credit cs ok nd fresh).2
    omega
  · omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

import TurmiteLean.Parity.CentralArea

/-! How many clocks did later line growth suppress? Re-test each
clock separately at the fixed width given by its own prefix. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

theorem grow (p t : List Event) (k : LineKey) :
    capacity (touched p) k ≤ capacity (touched (p++t)) k := by
  have clean : (touched p).Nodup := distinct_keys _
  apply List.Nodup.length_le_of_subset (clean.filter _)
  intro c m
  obtain ⟨mc,h⟩ := List.mem_filter.mp m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mc)
  exact List.mem_filter.mpr ⟨touched_mem _ e (List.mem_append_left _ he),h⟩

variable (start : SymbolField) (S : List Cell) (k : LineKey)

/-- The same whole-support score function is used throughout. At each
clock use the tolerance earned through that departure, fixed from the
opening of the replay. This is not an online varying-width ledger. -/
def candidate (p : List Event) (e : Event) :=
  decide (landing e < 512 ∧
    capacity (touched (p++[e])) k < 8 * critical start S k p e)

theorem replay_iff (p : List Event) (e : Event) :
    let b := tolerance (touched (p++[e])) k
    candidate start S k p e = true ↔
      landing e < 512 ∧ spent start S k b p < spent start S k b (p++[e]) := by
  intro b
  rw [candidate,decide_eq_true_eq,spent,spent,event_iff]
  unfold b tolerance
  omega

/-- The erased class consists exactly of clocks whose line reaches
the critical site count after this departure. -/
def retest (erased : Bool) (p : List Event) : List Event → Nat
  | [] => 0
  | e::es =>
    (if candidate start S k p e ∧
        (erased = false ∨ 8*critical start S k p e ≤ capacity S k) then 1 else 0) +
      retest erased (p++[e]) es

theorem partition (p t : List Event) (eq : S = touched (p++t)) :
    retest start S k false p t =
      (charges (marks start S k p t)).count 0 + retest start S k true p t := by
  induction t generalizing p with
  | nil => rfl
  | cons e es ih =>
    have tail := ih (p++[e]) (by rw [List.append_assoc,List.singleton_append]; exact eq)
    have le : capacity (touched (p++[e])) k ≤ capacity S k := by
      rw [eq,show e::es = [e]++es from rfl,← List.append_assoc]
      exact grow _ _ _
    have unit : (charges (e :: marks start S k (p++[e]) es)).count 0 =
        (charges (marks start S k (p++[e]) es)).count 0 + if landing e < 512 then 1 else 0 := by
      have div : landing e / 512 = 0 ↔ landing e < 512 := by omega
      simp [charges,List.count_cons,div]
    simp only [retest,marks,candidate,decide_eq_true_eq,charged_iff,Bool.true_eq_false,
      false_or,true_or,and_true]
    (repeat' split) <;> (try rw [unit]) <;> (try split) <;> omega

def candidates (ks : List LineKey) (t : List Event) (erased : Bool) :=
  (ks.map fun i => retest start (touched t) i erased [] t).sum

theorem growth_identity (ks : List LineKey) (t : List Event) :
    candidates start ks t false =
      (charges (chargedEvents start (touched t) ks t)).count 0 + candidates start ks t true := by
  induction ks with
  | nil => rfl
  | cons i is ih =>
    have h := partition start (touched t) i [] t rfl
    simp only [candidates,charges,chargedEvents,List.flatMap_cons,List.map_append,
      List.count_append,List.map_cons,List.sum_cons] at *
    omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

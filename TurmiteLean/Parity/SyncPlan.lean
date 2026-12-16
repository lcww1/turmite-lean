import TurmiteLean.Parity.SyncBudget

/-! The finite checks on rank schedules are separated from the physical
inputs. Neither a turn at a sampled crossing nor the starting colours
of the boundary sites are fields of a schedule. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

def full (vs : List Point) : Bool :=
  [0,1,2,3].all fun p : Symbol => [0,1,2,3].all fun q : Symbol =>
    vs.any fun v => decide (rotorOf (p+v.1) = .left ∧ rotorOf (q+v.2) = .left)

theorem full_ok (vs : List Point) (h : full vs = true) : Covers vs := by
  have four : ∀ p : Symbol, p ∈ [0,1,2,3] := by decide
  rintro ⟨p,q⟩
  obtain ⟨v,mem,ok⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h p (four p)) q (four q))
  exact ⟨v,mem,by unfold square; exact of_decide_eq_true ok⟩

-- 0 for a direct witness, 1 for a full grid, 2 for a three-point anchor.
abbrev Row := Nat × Cell × Cell × Side × Rotor × Bool × List Stamp

def item : Row → Claim
  | (0,z,_,_,_,_,[q]) => (z,[q.1])
  | (1,z,_,_,_,out,qs) => (z,budget out qs)
  | (2,z,_,_,_,out,[_,h,j]) => (z,budget out [h,j])
  | (_,z,_,_,_,_,_) => (z,[])

def check : Row → Bool
  | (0,_,_,_,_,out,[(s,v,t,_,_)]) =>
    decide (s+2 < v ∧ (if out then s = t else t+2 = v))
  | (1,_,_,_,_,_,qs) => full (qs.map fun q => q.2.2.2)
  | (2,_,_,_,_,_,[q,h,j]) =>
    decide (q.1 < q.2.2.1 ∧ q.2.2.1+3 < q.2.1) &&
    decide (h.2.2.2.1 = q.2.2.2.1 ∧ h.2.2.2.2 = q.2.2.2.2+2 ∧
      j.2.2.2.1 = q.2.2.2.1+2 ∧ j.2.2.2.2 = q.2.2.2.2)
  | _ => false

/-- Which quantities must be supplied by the walk extraction?
Direct witnesses use the previous short-leg predicate. Other rows
supply only the geometry, the trip windows and the two visit ranks. -/
def Input (σ : SymbolField) (a n : Nat) : Row → Prop
  | (0,z,_,_,_,_,[q]) => near σ a n q.1 z
  | (1,z,x,d,r,out,qs) =>
    Gate (departureCount σ a n) x d out r z ∧ ∀ q ∈ qs, Recorded σ a n x d q
  | (2,z,x,d,r,out,[q,h,j]) =>
    Gate (departureCount σ a n) x d out r z ∧
    (∃ k, CoreSide (departureCount σ a n) x d k) ∧
    Recorded σ a n x d q ∧ Recorded σ a n x d h ∧ Recorded σ a n x d j
  | _ => False

theorem sound (σ : SymbolField) (a n : Nat) (b : Row) (data : Input σ a n b)
    (ok : check b = true) : Evidence σ a n (item b) := by
  unfold Input at data
  split at data
  · exact .direct data
  · exact .grid data.1 data.2 (full_ok _ ok)
  · obtain ⟨gate,⟨k,flat⟩,q,h,j⟩ := data
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .anchor gate flat q h j ok.1.1 ok.1.2 ok.2
  · contradiction

def Valid (rs : List Row) :=
  rs.all check = true ∧ ((rs.map item).map Prod.fst).Nodup ∧
    ((rs.map item).flatMap Prod.snd).Nodup

theorem certified (σ : SymbolField) (a n : Nat) (rs : List Row)
    (data : ∀ b ∈ rs, Input σ a n b) (tested : Valid rs) :
    (∃ xs, Assigned σ a n (rs.map item) xs ∧ xs.Nodup ∧ xs.length = rs.length) ∧
      rs.length ≤ (ring σ a n true).length := by
  have ok : ∀ c ∈ rs.map item, Evidence σ a n c := by
    intro c mem
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
    exact sound σ a n b (data b h) (List.all_eq_true.mp tested.1 b h)
  simpa only [List.length_map] using area_credit _ ok tested.2.1 tested.2.2

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

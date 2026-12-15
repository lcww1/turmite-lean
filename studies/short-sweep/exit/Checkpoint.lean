import Literal
import History

/-!
# The connection to a blank run is conditional

The motion needs only the colours on the listed forward zone and the
head pose. Counting visited area needs the separate history bits too.
-/
namespace TurmiteLean.Highways.Reserve

structure Entry (s : State) : Prop where
  site : s.cell=(19720,-31748)
  heading : s.heading=.south
  mask : ∀ z,band.flag z → s.symbols z=seed.symbols z
  clear : ∀ z,band.Past z → s.symbols z=0

structure Departures (t : Nat) : Prop where
  mask : ∀ z,band.flag z → (run launch t).prior z=reference.prior z
  clear : ∀ z,band.Past z → (run launch t).prior z=false

theorem agrees {s : State} (h : Entry s) : Agree band.Scope reference s := by
  refine ⟨h.site,h.heading,?_⟩
  intro z hz
  rcases Zone.reach closure hz with active|past
  · exact h.mask _ active
  · rw [h.clear _ past]
    change 0=band.raw at0 z%8
    rw [band.absent _ past]

theorem continue_from {s : State} (h : Entry s) :
    Highway (fun t => (execute s t).observe) :=
  verified.continuation (agrees h)

theorem blank_from {T : Nat} (hit : Entry (orbit word T)) :
    Highway (fun t => (orbit word (T+t)).observe) :=
  verified.conditional (agrees hit)

theorem eventual {T : Nat} (hit : Entry (orbit word T)) {s p : Nat} {dx : Int}
    (h : XPeriod (fun t => (orbit word t).cell.1) s p dx) :
    1580∣p ∧ 1580*dx=8*p := by
  apply (blank_from hit).2.1 s p dx
  intro i hi
  simp only [State.observe,←Nat.add_assoc]
  exact h (T+i) (by omega)

theorem matched {T : Nat} (hit : Entry (orbit word T)) (hist : Departures T) :
    Aligned band.Scope reference (run launch T) 0 := by
  obtain ⟨loc,face,colours⟩:=agrees hit
  constructor
  · rw [blank_project,shift_zero,loc]
  · rw [blank_project,face]
  · intro z hz
    rw [blank_project,shift_zero,colours _ hz]
  · intro z hz
    rw [shift_zero]
    rcases Zone.reach closure hz with active|past
    · exact hist.mask _ active
    · rw [hist.clear _ past]
      change false=decide (band.raw at0 z ≠ 0)
      rw [band.absent _ past];rfl

theorem at_epoch (hit : Entry (orbit word epoch)) :
    Highway (fun i => (orbit word (epoch+i)).observe) :=
  blank_from hit

theorem every_translating_tail (hit : Entry (orbit word epoch))
    (s p : Nat) (dx : Int) (pos : 0<p)
    (h : ∀ t,s≤t → (orbit word (t+p)).cell.1=(orbit word t).cell.1+dx) :
    1580≤p ∧ 1580∣p ∧ 1580*dx=8*p :=
  ⟨Nat.le_of_dvd pos (eventual hit (s:=s) (p:=p) (dx:=dx) h).1,
    eventual hit (s:=s) (p:=p) (dx:=dx) h⟩

theorem area_steps (hit : Entry (orbit word epoch)) (hist : Departures epoch)
    (t : Nat) : Area (epoch+t+1580)=Area (epoch+t)+196 :=
  verified.history (matched hit hist) t

theorem area_count (hit : Entry (orbit word epoch)) (hist : Departures epoch)
    (initial : Area epoch=623826625) (k : Nat) :
    HasSize (Territory (epoch+1580*k)) (623826625+196*k) := by
  have eq := verified.history_repeated (matched hit hist) k
  rw [initial] at eq
  rw [←eq]
  exact area_cardinality _

end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.continue_from
#print axioms TurmiteLean.Highways.Reserve.at_epoch
#print axioms TurmiteLean.Highways.Reserve.every_translating_tail
#print axioms TurmiteLean.Highways.Reserve.area_steps
#print axioms TurmiteLean.Highways.Reserve.area_count

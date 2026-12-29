import Reach803
import OldTrips
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical

theorem ready {d p t a : ℕ} {s : Book} (l : a ≤ t) (e : book a = s)
    (h : (p+1)*(4*(d+p+2)) ≤ supply s 1 d) : ¬ Gap d p t := by
  rw [← e, ← supply_eq] at h
  intro g
  exact g.1 ((Nat.mul_le_mul_left (p+1) (single_limit (d+p) t)).trans
    (h.trans (card_le_card (trips_mono 1 d l))))

theorem settled8x0 (t : ℕ) : ¬ Gap 7 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 7 (by decide)
  exact ready (a:=142867) (by omega) at142867 (by decide +kernel)

theorem settled8x1 (t : ℕ) : ¬ Gap 7 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 7 (by decide)
  exact ready (a:=142867) (by omega) at142867 (by decide +kernel)

theorem settled9x0 (t : ℕ) : ¬ Gap 8 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 8 (by decide)
  exact ready (a:=142867) (by omega) at142867 (by decide +kernel)

theorem settled9x1 (t : ℕ) : ¬ Gap 8 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 8 (by decide)
  by_cases m222070 : t ≤ 222070
  · exact fun g => g.2 (enough (a:=142867) (by omega) m222070 at142867 at222070 (by decide +kernel))
  by_cases m282620 : t ≤ 282620
  · exact fun g => g.1 (enough (a:=222071) (by omega) m282620 at222071 at282620 (by decide +kernel))
  exact ready (a:=282621) (by omega) at282621 (by decide +kernel)

theorem settled10x0 (t : ℕ) : ¬ Gap 9 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 9 (by decide)
  by_cases m222040 : t ≤ 222040
  · exact fun g => g.2 (enough (a:=142867) (by omega) m222040 at142867 at222040 (by decide +kernel))
  by_cases m295703 : t ≤ 295703
  · exact fun g => g.1 (enough (a:=222041) (by omega) m295703 at222041 at295703 (by decide +kernel))
  exact ready (a:=295704) (by omega) at295704 (by decide +kernel)

theorem settled10x1 (t : ℕ) : ¬ Gap 9 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 9 (by decide)
  by_cases m271682 : t ≤ 271682
  · exact fun g => g.2 (enough (a:=142867) (by omega) m271682 at142867 at271682 (by decide +kernel))
  by_cases m369793 : t ≤ 369793
  · exact fun g => g.2 (enough (a:=271683) (by omega) m369793 at271683 at369793 (by decide +kernel))
  by_cases m475291 : t ≤ 475291
  · exact fun g => g.2 (enough (a:=369794) (by omega) m475291 at369794 at475291 (by decide +kernel))
  by_cases m608436 : t ≤ 608436
  · exact fun g => g.1 (enough (a:=475292) (by omega) m608436 at475292 at608436 (by decide +kernel))
  by_cases m629421 : t ≤ 629421
  · exact fun g => g.1 (enough (a:=608437) (by omega) m629421 at608437 at629421 (by decide +kernel))
  exact ready (a:=629422) (by omega) at629422 (by decide +kernel)

theorem settled11x0 (t : ℕ) : ¬ Gap 10 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 10 (by decide)
  by_cases m239198 : t ≤ 239198
  · exact fun g => g.1 (enough (a:=142867) (by omega) m239198 at142867 at239198 (by decide +kernel))
  by_cases m333083 : t ≤ 333083
  · exact fun g => g.2 (enough (a:=239199) (by omega) m333083 at239199 at333083 (by decide +kernel))
  by_cases m450659 : t ≤ 450659
  · exact fun g => g.1 (enough (a:=333084) (by omega) m450659 at333084 at450659 (by decide +kernel))
  exact ready (a:=450660) (by omega) at450660 (by decide +kernel)

theorem settled11x1 (t : ℕ) : ¬ Gap 10 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 10 (by decide)
  by_cases m369784 : t ≤ 369784
  · exact fun g => g.1 (enough (a:=142867) (by omega) m369784 at142867 at369784 (by decide +kernel))
  by_cases m500542 : t ≤ 500542
  · exact fun g => g.2 (enough (a:=369785) (by omega) m500542 at369785 at500542 (by decide +kernel))
  by_cases m740059 : t ≤ 740059
  · exact fun g => g.2 (enough (a:=500543) (by omega) m740059 at500543 at740059 (by decide +kernel))
  by_cases m1059651 : t ≤ 1059651
  · exact fun g => g.1 (enough (a:=740060) (by omega) m1059651 at740060 at1059651 (by decide +kernel))
  exact ready (a:=1059652) (by omega) at1059652 (by decide +kernel)

theorem settled12x0 (t : ℕ) : ¬ Gap 11 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 11 (by decide)
  by_cases m333070 : t ≤ 333070
  · exact fun g => g.1 (enough (a:=142867) (by omega) m333070 at142867 at333070 (by decide +kernel))
  by_cases m388772 : t ≤ 388772
  · exact fun g => g.1 (enough (a:=333071) (by omega) m388772 at333071 at388772 (by decide +kernel))
  by_cases m500505 : t ≤ 500505
  · exact fun g => g.2 (enough (a:=388773) (by omega) m500505 at388773 at500505 (by decide +kernel))
  by_cases m686118 : t ≤ 686118
  · exact fun g => g.2 (enough (a:=500506) (by omega) m686118 at500506 at686118 (by decide +kernel))
  by_cases m1054545 : t ≤ 1054545
  · exact fun g => g.1 (enough (a:=686119) (by omega) m1054545 at686119 at1054545 (by decide +kernel))
  exact ready (a:=1054546) (by omega) at1054546 (by decide +kernel)

theorem settled12x1 (t : ℕ) : ¬ Gap 11 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 11 (by decide)
  by_cases m605101 : t ≤ 605101
  · exact fun g => g.1 (enough (a:=142867) (by omega) m605101 at142867 at605101 (by decide +kernel))
  by_cases m1092085 : t ≤ 1092085
  · exact fun g => g.2 (enough (a:=605102) (by omega) m1092085 at605102 at1092085 (by decide +kernel))
  by_cases m1399234 : t ≤ 1399234
  · exact fun g => g.2 (enough (a:=1092086) (by omega) m1399234 at1092086 at1399234 (by decide +kernel))
  by_cases m1501977 : t ≤ 1501977
  · exact fun g => g.2 (enough (a:=1399235) (by omega) m1501977 at1399235 at1501977 (by decide +kernel))
  by_cases m1615814 : t ≤ 1615814
  · exact fun g => g.2 (enough (a:=1501978) (by omega) m1615814 at1501978 at1615814 (by decide +kernel))
  by_cases m2443062 : t ≤ 2443062
  · exact fun g => g.1 (enough (a:=1615815) (by omega) m2443062 at1615815 at2443062 (by decide +kernel))
  by_cases m2561919 : t ≤ 2561919
  · exact fun g => g.1 (enough (a:=2443063) (by omega) m2561919 at2443063 at2561919 (by decide +kernel))
  exact ready (a:=2561920) (by omega) at2561920 (by decide +kernel)

theorem settled13x0 (t : ℕ) (stop : t ≤ 2561920) : ¬ Gap 12 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 12 (by decide)
  by_cases m605101 : t ≤ 605101
  · exact fun g => g.1 (enough (a:=142867) (by omega) m605101 at142867 at605101 (by decide +kernel))
  by_cases m1065171 : t ≤ 1065171
  · exact fun g => g.1 (enough (a:=605102) (by omega) m1065171 at605102 at1065171 (by decide +kernel))
  by_cases m1371253 : t ≤ 1371253
  · exact fun g => g.2 (enough (a:=1065172) (by omega) m1371253 at1065172 at1371253 (by decide +kernel))
  exact fun g => g.1 (enough (a:=1371254) (by omega) stop at1371254 at2561920 (by decide +kernel))

theorem settled13x1 (t : ℕ) (stop : t ≤ 2561920) : ¬ Gap 12 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 12 (by decide)
  by_cases m1371248 : t ≤ 1371248
  · exact fun g => g.1 (enough (a:=142867) (by omega) m1371248 at142867 at1371248 (by decide +kernel))
  exact fun g => g.2 (enough (a:=1371249) (by omega) stop at1371249 at2561920 (by decide +kernel))

theorem settled14x0 (t : ℕ) (stop : t ≤ 2561920) : ¬ Gap 13 0 t := by
  by_cases v : t ≤ 142867
  · exact outside0 t v 13 (by decide)
  by_cases m1371248 : t ≤ 1371248
  · exact fun g => g.1 (enough (a:=142867) (by omega) m1371248 at142867 at1371248 (by decide +kernel))
  by_cases m1833217 : t ≤ 1833217
  · exact fun g => g.1 (enough (a:=1371249) (by omega) m1833217 at1371249 at1833217 (by decide +kernel))
  exact fun g => g.1 (enough (a:=1833218) (by omega) stop at1833218 at2561920 (by decide +kernel))

theorem settled14x1 (t : ℕ) (stop : t ≤ 2561920) : ¬ Gap 13 1 t := by
  by_cases v : t ≤ 142867
  · exact outside1 t v 13 (by decide)
  exact fun g => g.1 (enough (a:=142867) (by omega) stop at142867 at2561920 (by decide +kernel))

theorem ceiling15 (i : ℕ) (l : i ≤ 2561920) : row i ≤ 15 := by
  have e : (activations 1 14 2561920).card = 0 := by
    rw [demand_eq,at2561920]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem deep_absent {d p t : ℕ} (a : 14 ≤ d) (lim : t ≤ 2561920) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := ceiling15 i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

theorem safe0 (t d : ℕ) (a : 7 ≤ d) (b : d < 12) : ¬ Gap d 0 t := by
  interval_cases d
  · exact settled8x0 t
  · exact settled9x0 t
  · exact settled10x0 t
  · exact settled11x0 t
  · exact settled12x0 t

theorem initial0 (t : ℕ) (stop : t ≤ 2561920) (d : ℕ) (a : 7 ≤ d) : ¬ Gap d 0 t := by
  by_cases b : d < 12
  · exact safe0 t d a b
  by_cases c : 14 ≤ d
  · exact deep_absent c stop
  interval_cases d
  · exact settled13x0 t stop
  · exact settled14x0 t stop

theorem safe1 (t d : ℕ) (a : 7 ≤ d) (b : d < 12) : ¬ Gap d 1 t := by
  interval_cases d
  · exact settled8x1 t
  · exact settled9x1 t
  · exact settled10x1 t
  · exact settled11x1 t
  · exact settled12x1 t

theorem initial1 (t : ℕ) (stop : t ≤ 2561920) (d : ℕ) (a : 7 ≤ d) : ¬ Gap d 1 t := by
  by_cases b : d < 12
  · exact safe1 t d a b
  by_cases c : 14 ≤ d
  · exact deep_absent c stop
  interval_cases d
  · exact settled13x1 t stop
  · exact settled14x1 t stop


theorem both (t : ℕ) (h : t ≤ 2561920) (d : ℕ) : Allow 2 d t ∧ Enough d t :=
  ⟨atA t (initial0 t h) d,atB t (initial1 t h) d⟩

theorem closestA :
    summary 11 0 500543 = ⟨28421,25,25,25,19,29,29⟩ := by
  rw [inspect_eq at500543]
  decide +kernel

theorem closestB :
    summary 11 1 1531790 = ⟨87475,34,52,52,64,107,135⟩ := by
  rw [inspect_eq at1531790]
  decide +kernel

def Remaining (p : ℕ) := ∀ d ≥ 12, ∀ t > 2561920, AtRisk p d t → Helps p d t

theorem reduce_more (p : ℕ) (hp : p ≤ 1) (m : Remaining p) : Later p := by
  intro d a t _ risk
  by_cases small : d < 12
  · have u : ¬ Gap d p t := by
      interval_cases p
      · exact safe0 t d a small
      · exact safe1 t d a small
    apply (exact_shortage risk.1).mp
    exact Classical.byContradiction fun g => u ⟨mt (first d p t).mp (not_le_of_gt risk.1),g⟩
  by_cases early : t ≤ 2561920
  · have u : ¬ Gap d p t := by
      interval_cases p
      · exact initial0 t early d a
      · exact initial1 t early d a
    apply (exact_shortage risk.1).mp
    exact Classical.byContradiction fun g => u ⟨mt (first d p t).mp (not_le_of_gt risk.1),g⟩
  exact m d (by omega) t (by omega) risk

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay

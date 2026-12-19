import TurmiteLean.Highways.SingleRight.CommonPrefix
import TurmiteLean.Highways.SingleRight.IntervalFamily

/-! Extract the common heading sequence and the two endpoint clocks
without re-executing the transient. Used to prove a split is necessary. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval.Family

structure Summary (f : Family) (o t : Nat) : Prop where
  common : Common o t f.m (f.m+f.width)
  firstTime : (terminal f.m o t).clock = f.clock 0
  lastTime : (terminal (f.m+f.width) o t).clock = f.clock f.width
  firstHead : (terminal f.m o t).h = f.frame.dir .west
  lastHead : (terminal (f.m+f.width) o t).h = f.frame.dir .west

theorem summary (f : Family) (o span t : Nat) {s : Pair} (len : 5 ≤ span)
    (cert : many f.m (f.m+f.width) t (origin o) = s) (ok : f.accept o span s = true) :
    f.Summary o t := by
  simp only [accept,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨guard,lo⟩,hi⟩,l⟩,r⟩ := ok
  have good : Good (many f.m (f.m+f.width) t (origin o)) := by
    rw [cert]
    exact ⟨(Bool.and_eq_true_iff.mp guard).1,lo,hi⟩
  obtain ⟨ta,ea⟩ := f.sampled len l
  obtain ⟨tb,eb⟩ := f.sampled len r
  obtain ⟨a,b⟩ := projections f.m (f.m+f.width) t (origin o)
  rw [cert] at a b
  change s.lo = trajectory f.m o t at a
  change s.hi = trajectory (f.m+f.width) o t at b
  have e : terminal f.m o t = (stop f.m (f.m+f.width) s).lo := by
    rw [terminal,← a]; rfl
  have g : terminal (f.m+f.width) o t = (stop f.m (f.m+f.width) s).hi := by
    rw [terminal,← b]; rfl
  refine ⟨common_of_good good,?_,?_,?_,?_⟩
  · rw [e]; exact ta
  · rw [g]; exact tb
  · rw [e]; exact ea.heading
  · rw [g]; exact eb.heading

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval.Family

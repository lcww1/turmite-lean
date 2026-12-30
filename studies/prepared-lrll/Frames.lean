import Start05

/-!
Recover the entrance poses discarded by the public summary in Henrique Balieiro's
FourColourAnt.sound. Its construction of Valid is reused here (MIT, © 2026
Henrique Balieiro). The only finite computation added is the pair of poses.
-/
namespace TurmiteLean.Highways.PreparedLRLL
open FourColourAnt

def frames (c : Certificate) : Option (Pose × Pose) := do
  let e ← runSum c.rule c.half c.steps
    ⟨initBoard c.half c.initColor c.px c.py, c.half, c.half, 0⟩
  let g ← readBlocks c.rule c.half c.bs ⟨e, 0⟩
  return (poseOf c.half e, poseOf c.half g.e)

theorem entrances (c : Certificate) (ok : check c = true) (p q : Pose)
    (hf : frames c = some (p,q)) (k : Nat) :
    (run c.rule (total c.steps + lapStart c.bs k) (start c.initColor c.px c.py)).pose =
      p.shift (k * (q.x - p.x)) (k * (q.y - p.y)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hhalf, hpin, hfold, _, _, hrest⟩ := ok
  split at hrest
  · cases hrest
  · rename_i e0 he0
    split at hrest
    · cases hrest
    · rename_i g1 hg1
      simp only [frames, he0, Option.bind_eq_bind, Option.bind_some, hg1,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp only [checkLap, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hrest
      obtain ⟨hD, hdrift, hgood, _, _, _, _, _, hstrip, hleft⟩ := hrest
      have r0 : Tracks c.half ⟨initBoard c.half c.initColor c.px c.py, c.half, c.half, 0⟩
          (start c.initColor c.px c.py).grid (start c.initColor c.px c.py).pose :=
        ⟨initBoard_ok c.initColor hpin, by simp [start], by simp [start], by simp [start, dirx],
          by simp [start, diry], by simp, by simp; omega, by simp; omega⟩
      have r1 := runSum_ok c.rule c.half c.steps r0 he0
      rw [run_add]
      generalize hs : run c.rule (total c.steps) (start c.initColor c.px c.py) = s at r1 ⊢
      obtain ⟨B, a⟩ := s
      simp only at r1
      have l : DidRead c.rule c.half (word c.bs 0) B a ⟨e0, 0⟩ g1 :=
        readBlocks_ok c.rule c.half c.bs r1 hg1
      have hp := r1.pose
      rw [← hp] at hgood
      let gx : Int := (g1.e.X : Int) - (e0.X : Int)
      let gy : Int := (g1.e.Y : Int) - (e0.Y : Int)
      have v : Valid c.rule c.f c.bs a gx gy B (Seen c.half g1.V) :=
        { foldOK := hfold
          good := goodB_ok c.rule c.f c.bs a gx gy hgood
          drift_eq := hdrift
          closes := by
            rw [l.tracks.pose, hp]
            simp only [poseOf, Pose.shift, hD, Pose.mk.injEq, and_true]
            constructor <;> omega
          reads0 := l.reads
          visited := l.fresh
          leftover := fun z j hv => leftover_ok r1.grid l.tracks.grid hfold hstrip hleft z j hv }
      rw [(all_laps v k).1, hp]
      have hx : (poseOf c.half g1.e).x - (poseOf c.half e0).x = gx := by
        dsimp [poseOf, gx]; omega
      have hy : (poseOf c.half g1.e).y - (poseOf c.half e0).y = gy := by
        dsimp [poseOf, gy]; omega
      rw [hx, hy]

theorem poses : frames Start05.cert = some (⟨22,-13,1,0⟩, ⟨24,-15,1,0⟩) := by
  decide +kernel

end TurmiteLean.Highways.PreparedLRLL

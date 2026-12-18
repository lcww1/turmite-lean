import TurmiteLean.Highways.GrowingStrips.Tape

/-! Prefix transfer for arbitrary trajectories, including paths that grow on
all four sides. Counts are previous departures, so the blank count is zero. -/
namespace TurmiteLean.Highways.GrowingStrips
open PrefixCertificate

private theorem sample_read_bound (p : Word) {n t : Nat} (ht : t<n) :
    (sample p t).read < (sample p n).peak := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ < max (sample p n).peak ((sample p n).read+1)
    by_cases last : t=n
    · subst t; omega
    · have := ih (by omega); omega

/-- A bound on the maximum raw cell visit count through N steps suffices to
transfer every step up to N to any compatible rule, with its own modulus. -/
theorem visit_bound_transfer (p w : Word) (agree : Agrees p w) (N : Nat)
    (cap : (sample p N).peak≤p.turns.length) (t : Nat) (ht : t≤N) :
    (orbit w t).cell=(sample p t).cell ∧ (orbit w t).heading=(sample p t).heading ∧
    ∀ z, (orbit w t).symbols z=(sample p t).count z % w.turns.length := by
  induction t with
  | zero => simp [orbit,sample,blank,Model.count]
  | succ t ih =>
    obtain ⟨pos,face,field⟩ := ih (by omega)
    have read : (orbit w t).read=(sample p t).read%w.turns.length := by simp [State.read,Model.read,pos,field]
    have small : (sample p t).read<p.turns.length := Nat.lt_of_lt_of_le (sample_read_bound p (show t<N by omega)) cap
    simp only [orbit,step,sample,Model.next,read,agree _ small,pos,face]
    refine ⟨True.intro,True.intro,?_⟩
    intro z
    by_cases hz : z=(sample p t).cell
    · subst z
      simp [Model.count,Model.read,Nat.mod_add_mod]
    · simp [Model.count,hz,Ne.symm hz,field]

end TurmiteLean.Highways.GrowingStrips

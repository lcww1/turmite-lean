import Bias.Geodesic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {x y a b c d : Cell} {ds : List Cell}

theorem noReverse (h : Short s f x (a::b::ds)) : a+b ≠ 0 := by
  intro e
  have eq : tip x (a::b::ds) = tip x ds := by
    rw [tip,tip,add_assoc,add_comm b,e,add_zero]
  have z := shortMin h
  rw [eq] at z
  simpa using z _ (shortVia (shortTail (shortTail h)))

theorem noSquare (h : Short s f x (a::b::c::d::ds)) : a+b+c+d ≠ 0 := by
  intro e
  have eq : tip x (a::b::c::d::ds) = tip x ds := by
    simp only [tip]
    calc
      _ = tip x ds + (a+b+c+d) := by ac_rfl
      _ = _ := by rw [e,add_zero]
  have z := shortMin h
  rw [eq] at z
  have u := z _ (shortVia (shortTail (shortTail (shortTail (shortTail h)))))
  simp only [List.length_cons] at u
  omega

theorem encodeShort (h : Short s f x ds) (k : ℕ) (len : ds.length = 3*k+1) :
    ds ∈ itineraries k := by
  induction k generalizing ds with
  | zero =>
    match ds with
    | [] => simp at len
    | [a] => exact Finset.mem_image.mpr ⟨a,shortDir h,rfl⟩
    | a::b::ds => simp at len
  | succ k ih =>
    match ds with
    | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons,List.length_nil] at len;omega
    | a::b::c::d::ds =>
      have t := shortTail h
      have u := shortTail t
      have w := shortTail u
      simp only [List.length_cons] at len
      rw [itineraries]
      refine Finset.mem_biUnion.mpr ⟨d::ds,ih w (by simp only [List.length_cons];omega),
        Finset.mem_image.mpr ⟨(a,b,c),?_,rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨shortDir h,
        Finset.mem_product.mpr ⟨shortDir t,shortDir u⟩⟩,
        noReverse h,noReverse t,noReverse u,noSquare h⟩

theorem cutShort (h : Short s f x ds) {n : ℕ} (len : n ≤ ds.length) :
    ∃ l, Short s f x l ∧ l.length = n := by
  induction ds with
  | nil => exact ⟨[],h,by simp at len;exact len.symm⟩
  | cons d ds ih =>
    by_cases e : (d::ds).length = n
    · exact ⟨_,h,e⟩
    · exact ih (shortTail h) (by simp only [List.length_cons] at *;omega)

theorem fixedPrefix (h : Joined s f x y) {k : ℕ} (far : 2*(3*k+1) ≤ taxicab (y-x)) :
    ∃ ds ∈ itineraries k, Short s f x ds ∧ ds.length = 3*k+1 := by
  obtain ⟨l,t,rfl⟩ := findShort h
  obtain ⟨ds,u,len⟩ := cutShort t (n := 3*k+1) (by have := shortFar t;omega)
  exact ⟨_,encodeShort u k len,u,len⟩

end
end TurmiteLean.Redraw.Probability.Bias

import TurmiteLean.GeometricSkeleton

namespace TurmiteLean.GeometricExamples
/-- All rotor-L cells, with the manuscript's checkerboard twist. -/
def blank : Configuration := rotorConfiguration (fun _ => Rotor.left)

theorem blank_even (x y : Int) (h : (x+y)%2 = 0) : blank (x,y) = .neSw := by
  have hn : ¬ (x+y)%2 = 1 := by omega
  simp [blank,rotorConfiguration,Tile.ofRotor,oddColour,hn]
theorem blank_odd (x y : Int) (h : (x+y)%2 = 1) : blank (x,y) = .nwSe := by
  simp [blank,rotorConfiguration,Tile.ofRotor,oddColour,h]

theorem blank_period_four (p : LatticeHalfEdge) : blank.curveGraph.power 4 p = p := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  have even_odd : (x+y)%2 = 0 ∨ (x+y)%2 = 1 := by omega
  rcases even_odd with h | h
  all_goals
    cases s <;> simp (disch := omega) [blank_even,blank_odd,
      Configuration.curveGraph,Configuration.internalMatching,Configuration.internal,
      AlternatingGraph.power,AlternatingGraph.Q,externalMatching,cross,neighbour,
      Side.opposite,Tile.mate]

theorem blank_trajectory_three (p : LatticeHalfEdge) :
    SegmentExtraction.trajectory blank p 3 = blank.internal p := by
  have h := blank_period_four (blank.internal p)
  rw [AlternatingGraph.power_succ_right] at h
  simpa [SegmentExtraction.trajectory,Configuration.curveGraph,
    AlternatingGraph.Q,externalMatching,Configuration.internalMatching] using h

theorem blank_terminates (F : ExchangedCells) : SegmentExtraction.Terminates blank F := by
  intro p
  refine ⟨3, ?_⟩
  rw [blank_trajectory_three,Configuration.internal_cell]
  exact p.cell.property

def empty : ExchangedCells := ⟨[],by decide⟩
def single : ExchangedCells := ⟨[(0,0)],by decide⟩
def adjacent : ExchangedCells := ⟨[(0,0),(1,0)],by decide⟩
def separated : ExchangedCells := ⟨[(0,0),(4,0)],by decide⟩
def clusters : ExchangedCells := ⟨[(0,0),(1,0),(4,0),(8,0)],by decide⟩

theorem empty_terminates (T : Configuration) : SegmentExtraction.Terminates T empty := by
  intro p
  exact False.elim (by simpa [empty,ExchangedCells.Contains] using p.cell.property)
theorem empty_segments (T : Configuration) :
    HasCardinality (SegmentExtraction.GeometricSegment T empty) 0 :=
  SegmentExtraction.geometric_segment_cardinality T empty (empty_terminates T)
theorem single_segments : HasCardinality (SegmentExtraction.GeometricSegment blank single) 2 :=
  SegmentExtraction.geometric_segment_cardinality blank single (blank_terminates single)
theorem adjacent_segments : HasCardinality (SegmentExtraction.GeometricSegment blank adjacent) 4 :=
  SegmentExtraction.geometric_segment_cardinality blank adjacent (blank_terminates adjacent)
theorem separated_segments : HasCardinality (SegmentExtraction.GeometricSegment blank separated) 4 :=
  SegmentExtraction.geometric_segment_cardinality blank separated (blank_terminates separated)
theorem cluster_segments : HasCardinality (SegmentExtraction.GeometricSegment blank clusters) 8 :=
  SegmentExtraction.geometric_segment_cardinality blank clusters (blank_terminates clusters)

def adjacentEast : adjacent.Port := ⟨⟨(0,0),by decide⟩,.east⟩
def adjacentWest : adjacent.Port := ⟨⟨(1,0),by decide⟩,.west⟩
theorem adjacent_empty_segment (T : Configuration) :
    SegmentExtraction.FirstReturn T adjacent adjacentEast adjacentWest 0 :=
  SegmentExtraction.empty_segment T adjacent adjacentEast adjacentWest rfl
theorem adjacent_empty_endpoints_distinct : adjacentEast ≠ adjacentWest := by
  intro h
  have hs := congrArg HalfEdge.side h
  cases hs
theorem adjacent_extracted_empty :
    (SegmentExtraction.matching blank adjacent (blank_terminates adjacent)).mate adjacentEast = adjacentWest :=
  SegmentExtraction.empty_segment_endpoint blank adjacent (blank_terminates adjacent)
    adjacentEast adjacentWest rfl

def origin (s : Side) : single.Port := ⟨⟨(0,0),by decide⟩,s⟩
theorem single_port (p : single.Port) : p = origin p.side := by
  obtain ⟨c,s⟩ := p
  have hc : c = (origin s).cell := Subtype.ext
    (by simpa [single,ExchangedCells.Contains,origin] using c.property)
  cases hc
  rfl

def singleBlankEndpoint (s : Side) : single.Port := ⟨(origin s).cell,Tile.neSw.mate s⟩
theorem single_blank_return (s : Side) :
    SegmentExtraction.FirstReturn blank single (origin s) (singleBlankEndpoint s) 3 := by
  constructor
  · cases s <;> decide
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> cases s <;> decide
theorem single_extracted (s : Side) :
    (SegmentExtraction.matching blank single (blank_terminates single)).mate (origin s) =
      singleBlankEndpoint s :=
  (SegmentExtraction.segment_endpoint_iff blank single (blank_terminates single) _ _).mp
    ⟨3,single_blank_return s⟩

theorem separated_no_empty (p : separated.Port) :
    ¬ separated.Contains (cross (separated.global p)).cell := by
  obtain ⟨⟨c,hc⟩,s⟩ := p
  have hc : c = (0,0) ∨ c = (4,0) := by
    simpa [separated,ExchangedCells.Contains] using hc
  rcases hc with rfl | rfl <;> cases s <;>
    simp [separated,ExchangedCells.Contains,ExchangedCells.global,cross,neighbour]
theorem separated_positive_length {p q : separated.Port} {n : Nat}
    (h : SegmentExtraction.FirstReturn blank separated p q n) : 0 < n := by
  cases n with
  | zero =>
    apply False.elim (separated_no_empty p ?_)
    have he : cross (separated.global p) = separated.global q := h.1
    rw [he]
    exact q.cell.property
  | succ n => omega

theorem cluster_adjacency (c d : Cell) (hc : clusters.Contains c) (hd : clusters.Contains d)
    (ha : Adjacent c d) :
    (c = (0,0) ∧ d = (1,0)) ∨ (c = (1,0) ∧ d = (0,0)) := by
  have hc : c = (0,0) ∨ c = (1,0) ∨ c = (4,0) ∨ c = (8,0) := by
    simpa [clusters,ExchangedCells.Contains] using hc
  have hd : d = (0,0) ∨ d = (1,0) ∨ d = (4,0) ∨ d = (8,0) := by
    simpa [clusters,ExchangedCells.Contains] using hd
  rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;>
    obtain ⟨s,hs⟩ := ha <;> cases s <;> simp [neighbour] at hs ⊢

/-- Switch the old tile once; the new configuration is the blank tiling. -/
def sharedOld : Configuration := single.switchConfiguration blank
theorem shared_returns (s : Side) :
    SegmentExtraction.FirstReturn sharedOld single (origin s)
      ((GeometricSkeleton.repairingMatching sharedOld single).mate (origin s)) 3 := by
  constructor
  · cases s <;> decide
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> cases s <;> decide
theorem shared_terminates : SegmentExtraction.Terminates sharedOld single := by
  intro p
  rw [single_port p]
  refine ⟨3, ?_⟩
  rw [(shared_returns p.side).1]
  exact ((GeometricSkeleton.repairingMatching sharedOld single).mate (origin p.side)).cell.property
theorem shared_extracted_edge (p : single.Port) :
    (SegmentExtraction.matching sharedOld single shared_terminates).mate p =
      (GeometricSkeleton.repairingMatching sharedOld single).mate p := by
  rw [single_port p]
  exact (SegmentExtraction.segment_endpoint_iff sharedOld single shared_terminates _ _).mp
    ⟨3,shared_returns p.side⟩
theorem shared_new_blank : single.switchConfiguration sharedOld = blank :=
  single.switchConfiguration_involutive blank
theorem shared_segments : HasCardinality (SegmentExtraction.GeometricSegment sharedOld single) 2 :=
  SegmentExtraction.geometric_segment_cardinality sharedOld single shared_terminates
theorem shared_skeleton_two_ports (p q : single.Port) :
    (GeometricSkeleton.graph sharedOld single shared_terminates).Connected p q ↔
      q = p ∨ q = (GeometricSkeleton.repairingMatching sharedOld single).mate p := by
  have h := (GeometricSkeleton.graph sharedOld single shared_terminates).shared_edge_two_singletons p
    (shared_extracted_edge p)
  simpa [GeometricSkeleton.graph,shared_extracted_edge p] using h.2.2.1 q
theorem shared_parallel_edges (p : single.Port) :
    (GeometricSkeleton.graph sharedOld single shared_terminates).edgeAt p .segment ≠
      (GeometricSkeleton.graph sharedOld single shared_terminates).edgeAt p .repairing :=
  (GeometricSkeleton.graph sharedOld single shared_terminates).parallel_edges_distinct p

/-- An allowed infinite tiling for which a port never returns to the exchanged cell. -/
def uniform : Configuration := fun _ => Tile.neSw
theorem uniform_step_invariant (h : LatticeHalfEdge)
    (hs : h.side = .north ∨ h.side = .west) :
    (cross (uniform.internal h)).side = .north ∨
      (cross (uniform.internal h)).side = .west := by
  obtain ⟨c,s⟩ := h
  rcases hs with rfl | rfl <;>
    simp [uniform,Configuration.internal,cross,neighbour,Tile.mate,Side.opposite]
theorem uniform_step_positive (h : LatticeHalfEdge)
    (hs : h.side = .north ∨ h.side = .west) (hx : 1 ≤ h.cell.1) :
    1 ≤ (cross (uniform.internal h)).cell.1 := by
  obtain ⟨⟨x,y⟩,s⟩ := h
  change 1 ≤ x at hx
  rcases hs with rfl | rfl <;>
    simp [uniform,Configuration.internal,cross,neighbour,Tile.mate,Side.opposite] <;> omega
theorem uniform_trajectory_positive (n : Nat) :
    1 ≤ (SegmentExtraction.trajectory uniform (single.global (origin .east)) n).cell.1 := by
  have invariant : ∀ n,
      ((SegmentExtraction.trajectory uniform (single.global (origin .east)) n).side = .north ∨
       (SegmentExtraction.trajectory uniform (single.global (origin .east)) n).side = .west) ∧
      1 ≤ (SegmentExtraction.trajectory uniform (single.global (origin .east)) n).cell.1 := by
    intro n
    induction n with
    | zero => exact ⟨Or.inr rfl,by decide⟩
    | succ n ih =>
      rw [SegmentExtraction.trajectory_succ]
      exact ⟨uniform_step_invariant _ ih.1,uniform_step_positive _ ih.1 ih.2⟩
  exact (invariant n).2
theorem uniform_not_terminates : ¬ SegmentExtraction.Terminates uniform single := by
  intro ht
  obtain ⟨n,hn⟩ := ht (origin .east)
  have hc : (SegmentExtraction.trajectory uniform (single.global (origin .east)) n).cell = (0,0) := by
    simpa [single,ExchangedCells.Contains] using hn
  have hp := uniform_trajectory_positive n
  rw [hc] at hp
  contradiction
end TurmiteLean.GeometricExamples

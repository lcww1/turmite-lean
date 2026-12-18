import TurmiteLean.Highways.SquareCircuit.Ledger

namespace TurmiteLean.Highways.SquareCircuit

abbrev Plan := List Group
def Group.lane (g : Group) (a : Atom) : Lane := ⟨g.number,g.mode,a⟩
def Group.tag (g : Group) := 3*g.number+g.mode.selector
def lanes (p : Plan) := p.flatMap (fun g => g.atoms.map g.lane)
def visit (g : Group) (l k : Nat) := g.atoms.map (fun a => (g.lane a).event l k)
def groupRun (g : Group) (l : Nat) := (List.range (g.mode.copies l)).flatMap (visit g l)
def layer (p : Plan) (l : Nat) := p.flatMap (fun g => groupRun g l)
def itinerary (p : Plan) (n : Nat) := (List.range n).flatMap (layer p)

private theorem visit_key {g : Group} {l k} (ok : k<g.mode.copies l) (a : Atom) :
    ((g.lane a).event l k).mark.key = ⟨l,g.tag,k,a.tick⟩ := (lookup_event _ l k ok).2

private theorem visit_bounds {g : Group} {l k e} (ok : k<g.mode.copies l) (mem : e∈visit g l k) :
    e.mark.key.stage=l ∧ e.mark.key.group=g.tag ∧ e.mark.key.copy=k := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  simp [visit_key ok]

private theorem group_bounds {g : Group} {l e} (mem : e∈groupRun g l) :
    e.mark.key.stage=l ∧ e.mark.key.group=g.tag := by
  obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp mem
  have h := visit_bounds (List.mem_range.mp hk) he
  exact ⟨h.1,h.2.1⟩

private theorem stage_bounds {p : Plan} {l e} (mem : e∈layer p l) : e.mark.key.stage=l := by
  obtain ⟨g,_,he⟩ := List.mem_flatMap.mp mem
  exact (group_bounds (g:=g) he).1

def Ordered (p : Plan) : Prop :=
  p.Pairwise (fun g h => g.tag<h.tag) ∧ ∀ g∈p, g.atoms.Pairwise (fun a b => a.tick<b.tick)

private theorem ordered_itinerary {p : Plan} (sorted : Ordered p) (n : Nat) :
    (itinerary p n).Pairwise (fun e f => Before e.mark.key f.mark.key) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro l _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro g hg
      apply List.pairwise_flatMap.mpr
      constructor
      · intro k hk
        apply List.pairwise_map.mpr
        exact (sorted.2 g hg).imp (by intro a b hab; simp [Before,visit_key (List.mem_range.mp hk),hab])
      · apply List.pairwise_lt_range.imp_of_mem
        intro i j hi hj lt e he f hf
        obtain ⟨s,g₁,k⟩ := visit_bounds (List.mem_range.mp hi) he
        obtain ⟨t,g₂,k'⟩ := visit_bounds (List.mem_range.mp hj) hf
        simp [Before,s,t,g₁,g₂,k,k',lt]
    · apply sorted.1.imp
      intro g h lt e he f hf
      obtain ⟨s,t⟩ := group_bounds he
      obtain ⟨s',t'⟩ := group_bounds hf
      simp [Before,s,s',t,t',lt]
  · apply List.pairwise_lt_range.imp
    intro i j lt e he f hf
    simp [Before,stage_bounds he,stage_bounds hf,lt]

theorem itinerary_reads {cap : Nat} {p : Plan} (sorted : Ordered p) (good : ∀ z, Good (book (lanes p) (grid z)) cap)
    (n : Nat) (z : Cell) :
    readsAt (itinerary p n) z=List.range' 0 (readsAt (itinerary p n) z).length ∧
    (readsAt (itinerary p n) z).length≤cap := by
  apply reads_correct _ n _ good (ordered_itinerary sorted n) _ _ z
  · intro e he
    obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp he
    obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
    obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hit := lookup_event (g.lane a) l k (List.mem_range.mp hk)
    exact ⟨List.mem_filterMap.mpr ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨a,ha,rfl⟩⟩,hit.1⟩,
      by rw [hit.2]; change (l:Int)<(n:Int); exact_mod_cast List.mem_range.mp hl⟩
  · intro z m hm lim
    obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp hm
    obtain ⟨g,hg,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨atom,hat,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,k,hk,cell,mark,st⟩ := lookup_complete hit
    have lt : l<n := by omega
    exact ⟨_,List.mem_flatMap.mpr ⟨l,List.mem_range.mpr lt,List.mem_flatMap.mpr ⟨g,hg,
      List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_map.mpr ⟨atom,hat,rfl⟩⟩⟩⟩,cell,mark⟩

theorem itinerary_bound {cap : Nat} {p : Plan} (good : ∀ z, Good (book (lanes p) (grid z)) cap) {n e}
    (h : e∈itinerary p n) : e.mark.old<cap := by
  obtain ⟨l,_,he⟩ := List.mem_flatMap.mp h
  obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
  obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  apply (good _).bound
  exact List.mem_filterMap.mpr ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨a,ha,rfl⟩⟩,
    (lookup_event (g.lane a) l k (List.mem_range.mp hk)).1⟩

end TurmiteLean.Highways.SquareCircuit

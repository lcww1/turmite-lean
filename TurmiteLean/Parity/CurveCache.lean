import TurmiteLean.Parity.DecisionAnchor

/-!
# The finite curve-label cache

M7_PARITY_REDUCTION.md v4 §4: "a curve cache: every traced 𝒯_i curve is stored as (its arc set, its τ_i …),
keyed by each of its arcs …, so a decision cell whose other arc lies on an already traced curve is decided
without a new trace", and in the anchor search "the arc entered is already in the curve cache → return its
stored value". Here the cache is a finite inspectable association list `CurveCache` of (key, label) pairs:

* the key is an ENTRY-HALF-EDGE representative of a local tile arc — the directed state through which the
  traversal enters the arc. `keyArc T e` is the local (cell, corner) arc of a half-edge, `keyArc_mate` shows
  both half-edges of an arc give the same arc, and `entry_eq_of_keyArc_eq` that an arc has exactly one entry
  representative — the correspondence between the key and the arc;
* the label is a curve label τ_i; `NodeKind.bitOf` converts it to the decision bit (p′ = τ at node (7′),
  π′ = 1 + τ at node (11′), `bitOf_complement`);
* `lookup` is an ordinary search on the stored finite keys (decidable half-edge equality), `insert` prepends
  (key, label) pairs, `empty` is the empty list. The type holds no σ₀, tiling, history, component
  identifier or membership function.

`CacheSound σ₀ hb i c` — every stored label is the actual crossing parity of its key at the FIXED return T_i
— is stated separately: the empty cache is sound (`empty_sound`), a hit on a sound cache is the actual parity
(`lookup_sound`), an insertion of keys whose actual parity is the inserted label preserves soundness
(`insert_sound`) and the values of existing keys (`lookup_insert_sound`: a shadowed entry carried the same
parity), and two entries for one key agree (`sound_consistent`) — consistency is derived from soundness, not
assumed. `KeysEntry` records that every key is an entry representative. The cache's lifetime is one return
T_i: soundness is indexed by i and nothing transports it across a lap.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Keys and local arcs -/

/-- The local (cell, corner) arc of a half-edge in a tiling. -/
def keyArc (T : Configuration) (e : LatticeHalfEdge) : StoredArc := ⟨e.cell, (T e.cell).corner e.side⟩

/-- Both half-edges of a tile arc have the same local arc. -/
theorem keyArc_mate (T : Configuration) (x : Cell) (s : Side) :
    keyArc T ⟨x, (T x).mate s⟩ = keyArc T ⟨x, s⟩ := by
  unfold keyArc
  simp only
  rw [Tile.partner_same_corner]

/-- An entry side and its tile mate differ in entry status. -/
theorem entry_mate_ne (x : Cell) (t : Tile) (s : Side) (hs : entryB (oddColour x) s = true) :
    entryB (oddColour x) (t.mate s) = false := by
  have h := TruchetOrientation.internal_entry (fun _ => t) ⟨x, s⟩
  rw [isEntry_eq', isEntry_eq'] at h
  simp only at h
  rw [hs] at h
  exact h

/-- A local arc has exactly one entry-half-edge representative: two entry half-edges with the same local
arc are equal. -/
theorem entry_eq_of_keyArc_eq (T : Configuration) (e e' : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e = true) (he' : TruchetOrientation.isEntry e' = true)
    (h : keyArc T e = keyArc T e') : e = e' := by
  obtain ⟨x, s⟩ := e
  obtain ⟨x', s'⟩ := e'
  unfold keyArc at h
  simp only [StoredArc.mk.injEq] at h
  obtain ⟨hx, hc⟩ := h
  subst hx
  rw [isEntry_eq'] at he he'
  simp only at he he'
  have hside : cornerHasSide ((T x).corner s) s' = true := by
    rw [hc]
    exact corner_hasSide_self (T x) s'
  rcases (hasSide_corner_iff (T x) s s').mp hside with hss | hss
  · rw [hss]
  · exfalso
    have := entry_mate_ne x (T x) s he
    rw [← hss, he'] at this
    cases this

/-! ## The cache -/

/-- A finite association list of (entry-half-edge key, curve label). -/
structure CurveCache where
  entries : List (LatticeHalfEdge × Parity)

namespace CurveCache

/-- The empty cache. -/
def empty : CurveCache := ⟨[]⟩

/-- An ordinary lookup on a finite association list: the first entry with the key. -/
def lookupList : List (LatticeHalfEdge × Parity) → LatticeHalfEdge → Option Parity
  | [], _ => none
  | (k, v) :: rest, e => if k = e then some v else lookupList rest e

/-- An ordinary lookup on the stored finite keys. -/
def lookup (c : CurveCache) (e : LatticeHalfEdge) : Option Parity := lookupList c.entries e

theorem lookupList_some_mem : ∀ (l : List (LatticeHalfEdge × Parity)) (e : LatticeHalfEdge) (v : Parity),
    lookupList l e = some v → (e, v) ∈ l
  | [], _, _, h => by cases h
  | (k, v') :: rest, e, v, h => by
    unfold lookupList at h
    by_cases hk : k = e
    · simp only [hk, ↓reduceIte] at h
      cases h
      subst hk
      exact List.mem_cons_self ..
    · simp only [hk, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (lookupList_some_mem rest e v h)

theorem lookupList_isSome_of_mem : ∀ (l : List (LatticeHalfEdge × Parity)) (e : LatticeHalfEdge) (v : Parity),
    (e, v) ∈ l → ∃ v', lookupList l e = some v'
  | [], _, _, h => by cases h
  | (k, v') :: rest, e, v, h => by
    unfold lookupList
    by_cases hk : k = e
    · simp only [hk, ↓reduceIte]
      exact ⟨v', rfl⟩
    · simp only [hk, ↓reduceIte]
      rcases List.mem_cons.mp h with h' | h'
      · exfalso
        apply hk
        exact (Prod.mk.inj h').1.symm
      · exact lookupList_isSome_of_mem rest e v h'

/-- Insertion of a label for a finite list of keys. -/
def insert (c : CurveCache) (keys : List LatticeHalfEdge) (v : Parity) : CurveCache :=
  ⟨keys.map (fun k => (k, v)) ++ c.entries⟩

theorem lookup_empty (e : LatticeHalfEdge) : empty.lookup e = none := rfl

/-- A hit is a stored entry. -/
theorem lookup_some_mem (c : CurveCache) (e : LatticeHalfEdge) (v : Parity) (h : c.lookup e = some v) :
    (e, v) ∈ c.entries :=
  lookupList_some_mem c.entries e v h

/-- A stored key is found (with some stored value). -/
theorem lookup_isSome_of_mem (c : CurveCache) (e : LatticeHalfEdge) (v : Parity) (h : (e, v) ∈ c.entries) :
    ∃ v', c.lookup e = some v' :=
  lookupList_isSome_of_mem c.entries e v h

theorem mem_insert_of_mem (c : CurveCache) (keys : List LatticeHalfEdge) (v : Parity)
    (p : LatticeHalfEdge × Parity) (hp : p ∈ c.entries) : p ∈ (c.insert keys v).entries :=
  List.mem_append.mpr (Or.inr hp)

theorem mem_insert_iff (c : CurveCache) (keys : List LatticeHalfEdge) (v : Parity)
    (p : LatticeHalfEdge × Parity) :
    p ∈ (c.insert keys v).entries ↔ (p.1 ∈ keys ∧ p.2 = v) ∨ p ∈ c.entries := by
  unfold insert
  simp only
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨k, hk, rfl⟩ | h)
    · exact Or.inl ⟨hk, rfl⟩
    · exact Or.inr h
  · rintro (⟨hk, hv⟩ | h)
    · left
      refine ⟨p.1, hk, ?_⟩
      rw [← hv]
    · exact Or.inr h

/-! ## Soundness at a fixed return -/

/-- Every stored label is the actual crossing parity of its key at the return T_i of σ₀. -/
def Sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (c : CurveCache) : Prop :=
  ∀ p ∈ c.entries, historyParity σ₀ hb i p.1 = p.2

/-- Every key is an entry-half-edge representative. -/
def KeysEntry (c : CurveCache) : Prop := ∀ p ∈ c.entries, TruchetOrientation.isEntry p.1 = true

theorem empty_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) : Sound σ₀ hb i empty :=
  fun _ hp => by cases hp

theorem empty_keysEntry : KeysEntry empty := fun _ hp => by cases hp

/-- A hit on a sound cache is the actual crossing parity of the key. -/
theorem lookup_sound {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {c : CurveCache}
    (hc : Sound σ₀ hb i c) (e : LatticeHalfEdge) (v : Parity) (h : c.lookup e = some v) :
    historyParity σ₀ hb i e = v :=
  hc _ (lookup_some_mem c e v h)

/-- Insertion of keys whose actual parity is the inserted label preserves soundness. -/
theorem insert_sound {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {c : CurveCache}
    (hc : Sound σ₀ hb i c) (keys : List LatticeHalfEdge) (v : Parity)
    (hk : ∀ k ∈ keys, historyParity σ₀ hb i k = v) : Sound σ₀ hb i (c.insert keys v) := by
  intro p hp
  rcases (mem_insert_iff c keys v p).mp hp with ⟨hk', hv⟩ | h
  · rw [hv]
    exact hk p.1 hk'
  · exact hc p h

theorem insert_keysEntry {c : CurveCache} (hc : KeysEntry c) (keys : List LatticeHalfEdge) (v : Parity)
    (hk : ∀ k ∈ keys, TruchetOrientation.isEntry k = true) : KeysEntry (c.insert keys v) := by
  intro p hp
  rcases (mem_insert_iff c keys v p).mp hp with ⟨hk', _⟩ | h
  · exact hk p.1 hk'
  · exact hc p h

/-- **Consistency of overlapping entries**: on a sound cache two entries for one key carry the same label
(both are the key's actual parity). -/
theorem sound_consistent {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {c : CurveCache}
    (hc : Sound σ₀ hb i c) (e : LatticeHalfEdge) (v v' : Parity) (h : (e, v) ∈ c.entries)
    (h' : (e, v') ∈ c.entries) : v = v' :=
  (hc _ h).symm.trans (hc _ h')

/-- A sound insertion preserves the value of every existing key: a shadowed entry carried the same
parity. -/
theorem lookup_insert_sound {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {c : CurveCache}
    (hc : Sound σ₀ hb i c) (keys : List LatticeHalfEdge) (v : Parity)
    (hk : ∀ k ∈ keys, historyParity σ₀ hb i k = v) (e : LatticeHalfEdge) (v' : Parity)
    (h : c.lookup e = some v') : (c.insert keys v).lookup e = some v' := by
  have hs := insert_sound hc keys v hk
  obtain ⟨v'', hv''⟩ := lookup_isSome_of_mem (c.insert keys v) e v' (mem_insert_of_mem c keys v (e, v') (lookup_some_mem c e v' h))
  rw [hv'']
  have h1 := lookup_sound hs e v'' hv''
  have h2 := lookup_sound hc e v' h
  rw [h1] at h2
  rw [h2]

end CurveCache

/-- The decision bits of the two node kinds for one curve label are complements. -/
theorem bitOf_complement (v : Parity) : NodeKind.bitOf .node11 v = 1 + NodeKind.bitOf .node7 v := rfl

end TurmiteLean.Parity

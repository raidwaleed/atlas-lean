/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.EndAlgebra
public import MathlibExt.GroupTheory.Kourovka13Problem12.Reduction

/-!
# The subdivided tree of a compatible family of splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open EndAlg SimpleGraph MulAction CerednikDrinfeld.Mumford

universe u

variable {G : Type u} [Group G]

/- A nonempty finite family of pairwise compatible splittings. -/
structure SplittingSystem (G : Type u) [Group G] where
  cells : Set (FinSplitting G)
  finite : cells.Finite
  nonempty : cells.Nonempty
  compat : cells.Pairwise FinSplitting.Compat

namespace SplittingSystem

variable (S : SplittingSystem G)

/- The oriented sides of the splittings in the family. -/
def sides : Set (EndAlg G) := {a | ∃ s ∈ S.cells, a ∈ s}

/- Intervals in the partially ordered set of sides are finite. -/
def Discrete : Prop := ∀ a b : S.sides, {c : S.sides | a < c ∧ c < b}.Finite

/- Each oriented side has finite stabilizer. -/
def Proper : Prop := ∀ a : S.sides, Finite (stabilizer G a.val)

/- Reversing an oriented side. -/
def flip (a : S.sides) : S.sides := ⟨a.valᶜ, by
  obtain ⟨s, hs, ha⟩ := a.property
  exact ⟨s, hs, FinSplitting.compl_mem ha⟩⟩

/- Reversal is an involution. -/
@[simp] theorem flip_flip (a : S.sides) : S.flip (S.flip a) = a := Subtype.ext (compl_compl _)

/- Every oriented side defines a nontrivial cut. -/
theorem isCut (a : S.sides) : IsCut a.val := by
  obtain ⟨_, _, ha⟩ := a.property
  exact FinSplitting.isCut ha

/- Sides of the system are mutually nested. -/
theorem nested (a b : S.sides) : Nested a.val b.val := by
  obtain ⟨s, hs, ha⟩ := a.property
  obtain ⟨t, ht, hb⟩ := b.property
  by_cases h : s = t
  · subst t; exact FinSplitting.nested ha hb
  exact S.compat hs ht h _ ha _ hb

private theorem not_below_flip (a : S.sides) : ¬ a ≤ S.flip a := by
  intro h
  apply (S.isCut a).ne_bot
  exact (inf_eq_left.mpr (show a.val ≤ a.valᶜ from h)).symm.trans inf_compl_eq_bot

private theorem not_above_flip (a : S.sides) : ¬ S.flip a ≤ a := by
  simpa using S.not_below_flip (S.flip a)

private theorem reverse_le {a b : S.sides} : S.flip a ≤ S.flip b ↔ b ≤ a :=
  compl_le_compl_iff_le (x := b.val) (y := a.val)

private theorem reverse_lt {a b : S.sides} : S.flip a < S.flip b ↔ b < a :=
  compl_lt_compl_iff_lt (x := b.val) (y := a.val)

/- Sides through the endpoint on side `a`. -/
def tipSet (a : S.sides) : Set S.sides := {b | a ≤ b ∨ S.flip a < b}

/- Sides through the midpoint of the edge with side `a`. -/
def midSet (a : S.sides) : Set S.sides := {b | a < b ∨ S.flip a < b}

/- A vertex is recorded by the sides on whose open half-tree it lies. The two types
of vertices are endpoints of original edges and their subdivision points. -/
@[ext] structure Point where
  view : Set S.sides
  rep : ∃ a : S.sides, view = S.tipSet a ∨ view = S.midSet a

/- Endpoint of the edge on the specified side. -/
def tip (a : S.sides) : S.Point := ⟨S.tipSet a, a, Or.inl rfl⟩

/- Midpoint of the edge specified by either of its sides. -/
def mid (a : S.sides) : S.Point := ⟨S.midSet a, a, Or.inr rfl⟩

/- The midpoint is independent of the orientation. -/
@[simp] theorem mid_flip (a : S.sides) : S.mid (S.flip a) = S.mid a := by
  ext b
  change (S.flip a < b ∨ S.flip (S.flip a) < b) ↔ (a < b ∨ S.flip a < b)
  rw [flip_flip, or_comm]

/- A side contains its own endpoint. -/
theorem self_mem_tip (a : S.sides) : a ∈ (S.tip a).view := Or.inl le_rfl

/- A side does not contain its midpoint. -/
theorem self_notMem_mid (a : S.sides) : a ∉ (S.mid a).view := by
  rintro (h | h)
  · exact lt_irrefl _ h
  · exact S.not_above_flip a h.le

/- Each endpoint chooses at least one side of each edge. -/
private theorem tip_choice (a b : S.sides) : b ∈ (S.tip a).view ∨ S.flip b ∈ (S.tip a).view := by
  rcases S.nested a b with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · rcases (show S.flip a ≤ b from h).eq_or_lt with h | h
    · rw [← h, flip_flip]; exact Or.inr (S.self_mem_tip a)
    · exact Or.inl (Or.inr h)
  · rcases (show S.flip a ≤ S.flip b from h).eq_or_lt with h | h
    · have he := congrArg S.flip h
      rw [flip_flip, flip_flip] at he
      rw [← he]; exact Or.inl (S.self_mem_tip a)
    · exact Or.inr (Or.inr h)

/- No midpoint is an old vertex. -/
theorem tip_ne_mid (a b : S.sides) : S.tip a ≠ S.mid b := by
  intro he
  have hc := S.tip_choice a b
  rw [he] at hc
  exact hc.elim (S.self_notMem_mid b) (by simpa using S.self_notMem_mid (S.flip b))

/- The edge from a midpoint to its endpoint changes membership only in the given side. -/
theorem tip_view (a : S.sides) : (S.tip a).view = insert a (S.mid a).view := by
  ext b
  change (a ≤ b ∨ S.flip a < b) ↔ b = a ∨ a < b ∨ S.flip a < b
  rw [le_iff_lt_or_eq, eq_comm (a := b) (b := a)]
  tauto

/- Edges are half-edges of the original splitting tree. -/
def graph : SimpleGraph S.Point where
  Adj x y := ∃ a : S.sides, (x = S.tip a ∧ y = S.mid a) ∨ (y = S.tip a ∧ x = S.mid a)
  symm := ⟨by rintro _ _ ⟨a, h⟩; exact ⟨a, h.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨a, h⟩
    obtain ⟨rfl, he⟩ := h.elim id id
    exact S.tip_ne_mid _ _ he⟩

/- Each original side gives an adjacent endpoint and midpoint. -/
theorem adjacent (a : S.sides) : S.graph.Adj (S.tip a) (S.mid a) := ⟨a, Or.inl ⟨rfl, rfl⟩⟩

private theorem bridge (a : S.sides) : S.graph.IsBridge s(S.tip a, S.mid a) := by
  rw [isBridge_iff, reachable_iff_reflTransGen]
  intro h
  suffices ∀ y, Relation.ReflTransGen (S.graph.deleteEdges {s(S.tip a, S.mid a)}).Adj
      (S.tip a) y → a ∈ y.view from S.self_notMem_mid a (this _ h)
  intro y hy
  induction hy with
  | refl => exact S.self_mem_tip a
  | @tail x y _ he ih =>
    obtain ⟨⟨b, hh⟩, hn⟩ := deleteEdges_adj.mp he
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [S.tip_view] at ih
      exact ih.resolve_left (fun h => hn (by rw [h]; rfl))
    · rw [S.tip_view]
      exact Or.inr ih

/- Deleting any half-edge disconnects its ends. -/
private theorem acyclic : S.graph.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro _ _ ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact S.bridge a
  · rw [Sym2.eq_swap]; exact S.bridge a

private theorem tip_subset {a b : S.sides} (hab : a < b)
    (hgap : ∀ c : S.sides, a < c → c < b → False) : (S.tip (S.flip a)).view ⊆ (S.tip b).view := by
  intro c hc
  change S.flip a ≤ c ∨ S.flip (S.flip a) < c at hc
  rw [flip_flip] at hc
  rcases hc with h | h
  · exact Or.inr ((S.reverse_lt.mpr hab).trans_le h)
  have hn : ¬ c ≤ S.flip b := fun he => S.not_below_flip a
    (h.le.trans (he.trans (S.reverse_le.mpr hab.le)))
  rcases S.nested b c with k | k | k | k
  · exact Or.inl k
  · exact (hn (show c.val ≤ b.valᶜ from le_compl_comm.mp k)).elim
  · rcases (show S.flip b ≤ c from k).eq_or_lt with he | he
    · exact (hn he.ge).elim
    exact Or.inr he
  · rcases (show c ≤ b from compl_le_compl_iff_le.mp k).eq_or_lt with he | he
    · exact Or.inl he.ge
    exact (hgap c h he).elim

/- Sides separated by no intermediate side have a common endpoint. -/
theorem tip_eq_of_gap {a b : S.sides} (hab : a < b)
    (hgap : ∀ c : S.sides, a < c → c < b → False) : S.tip (S.flip a) = S.tip b := by
  apply Point.ext
  apply Set.Subset.antisymm (S.tip_subset hab hgap)
  have rev : ∀ c : S.sides, S.flip b < c → c < S.flip a → False := by
    intro c h₁ h₂
    exact hgap (S.flip c) (by simpa using S.reverse_lt.mpr h₂)
      (by simpa using S.reverse_lt.mpr h₁)
  simpa using S.tip_subset (S.reverse_lt.mpr hab) rev

/- The two endpoints of an original edge are connected through its midpoint. -/
private theorem reach_flip (a : S.sides) : S.graph.Reachable (S.tip a) (S.tip (S.flip a)) := by
  have h := S.adjacent (S.flip a)
  rw [mid_flip] at h
  exact (S.adjacent a).reachable.trans h.reachable.symm

private theorem reach_le (hd : S.Discrete) (a b : S.sides) (hab : a ≤ b) :
    S.graph.Reachable (S.tip a) (S.tip b) := by
  let J (x y : S.sides) := {c : S.sides | x < c ∧ c < y}
  generalize hn : (J a b).ncard = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rcases hab.eq_or_lt with he | h
    · rw [he]
    by_cases hne : (J a b).Nonempty
    · obtain ⟨c, hac, hcb⟩ := hne
      have h₁ : J a c ⊂ J a b :=
        ⟨fun _ hx => ⟨hx.1, hx.2.trans hcb⟩, fun he => (lt_irrefl c) (he ⟨hac, hcb⟩).2⟩
      have h₂ : J c b ⊂ J a b :=
        ⟨fun _ hx => ⟨hac.trans hx.1, hx.2⟩, fun he => (lt_irrefl c) (he ⟨hac, hcb⟩).1⟩
      exact (ih _ ((Set.ncard_lt_ncard h₁ (hd a b)).trans_eq hn) a c hac.le rfl).trans
        (ih _ ((Set.ncard_lt_ncard h₂ (hd a b)).trans_eq hn) c b hcb.le rfl)
    have he := S.tip_eq_of_gap h (fun c hc hc' => hne ⟨c, hc, hc'⟩)
    rw [← he]
    exact S.reach_flip a

/- Every point is either an old vertex or a subdivision point. -/
theorem cases_point (x : S.Point) : ∃ a : S.sides, x = S.tip a ∨ x = S.mid a := by
  obtain ⟨a, ha | ha⟩ := x.rep
  · exact ⟨a, Or.inl (Point.ext ha)⟩
  · exact ⟨a, Or.inr (Point.ext ha)⟩

/- The subdivided graph of a discrete nonempty system is a tree. -/
theorem isTree (hd : S.Discrete) : S.graph.IsTree := by
  have reach (a b : S.sides) : S.graph.Reachable (S.tip a) (S.tip b) := by
    rcases S.nested a b with h | h | h | h
    · exact S.reach_le hd a b h
    · exact (S.reach_le hd a (S.flip b) h).trans (S.reach_flip b).symm
    · exact (S.reach_flip a).trans (S.reach_le hd (S.flip a) b h)
    · exact (S.reach_le hd b a (compl_le_compl_iff_le.mp h)).symm
  obtain ⟨s, hs⟩ := S.nonempty
  obtain ⟨a, ha⟩ := s.exists_mem
  let b : S.sides := ⟨a, s, hs, ha⟩
  refine ⟨S.graph.connected_iff_exists_forall_reachable.mpr ⟨S.tip b, ?_⟩, S.acyclic⟩
  intro x
  obtain ⟨c, rfl | rfl⟩ := S.cases_point x
  · exact reach b c
  · exact (reach b c).trans (S.adjacent c).reachable

section Transport

variable (e : S.sides ≃o S.sides) (he : ∀ a, e (S.flip a) = S.flip (e a))

include he in
private theorem tip_image (a : S.sides) : e '' S.tipSet a = S.tipSet (e a) := by
  ext b
  obtain ⟨b, rfl⟩ := e.surjective b
  simp [Set.mem_image, tipSet, ← he]

include he in
private theorem mid_image (a : S.sides) : e '' S.midSet a = S.midSet (e a) := by
  ext b
  obtain ⟨b, rfl⟩ := e.surjective b
  simp [Set.mem_image, midSet, ← he]

/- An order automorphism of the sides commuting with reversal acts on the points. -/
def transport (he : ∀ a, e (S.flip a) = S.flip (e a)) (x : S.Point) : S.Point where
  view := e '' x.view
  rep := by
    obtain ⟨a, ha | ha⟩ := x.rep
    · exact ⟨e a, Or.inl (by rw [ha, S.tip_image e he])⟩
    · exact ⟨e a, Or.inr (by rw [ha, S.mid_image e he])⟩

/- Transport preserves the oriented endpoints. -/
theorem transport_tip (a : S.sides) : S.transport e he (S.tip a) = S.tip (e a) :=
  Point.ext (S.tip_image e he a)

/- Transport preserves edge midpoints. -/
theorem transport_mid (a : S.sides) : S.transport e he (S.mid a) = S.mid (e a) :=
  Point.ext (S.mid_image e he a)

/- Transport along an order automorphism respecting reversal permutes the points. -/
theorem transport_bijective : Function.Bijective (S.transport e he) := by
  constructor
  · intro x y h
    exact Point.ext (e.injective.image_injective (congrArg Point.view h))
  · intro x
    obtain ⟨a, ha⟩ := S.cases_point x
    obtain ⟨b, rfl⟩ := e.surjective a
    rcases ha with rfl | rfl
    · exact ⟨S.tip b, S.transport_tip e he b⟩
    · exact ⟨S.mid b, S.transport_mid e he b⟩

/- Transport sends adjacent points to adjacent points. -/
theorem transport_adj {x y : S.Point} (h : S.graph.Adj x y) :
    S.graph.Adj (S.transport e he x) (S.transport e he y) := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [transport_tip, transport_mid]; exact S.adjacent _
  · rw [transport_tip, transport_mid]; exact (S.adjacent _).symm

end Transport

/- Left translation on the set of sides. -/
instance sideAction : MulAction G S.sides where
  smul g a := ⟨g • a.val, by
    obtain ⟨s, hs, ha⟩ := a.property
    exact ⟨s, hs, FinSplitting.smul_mem g ha⟩⟩
  one_smul a := Subtype.ext (one_smul G a.val)
  mul_smul g h a := Subtype.ext (mul_smul g h a.val)

/- Translation on sides commutes with reversal. -/
theorem smul_flip (g : G) (a : S.sides) : g • S.flip a = S.flip (g • a) :=
  Subtype.ext (EndAlg.smul_compl _ _)

/- The order isomorphism of sides given by a group element. -/
def translate (g : G) : S.sides ≃o S.sides where
  toEquiv := MulAction.toPerm g
  map_rel_iff' {a b} := EndAlg.smul_le_smul_iff (g := g) (a := a.val) (b := b.val)

/- The action on the subdivided tree induced by translation of sides. -/
instance pointAction : MulAction G S.Point where
  smul g := S.transport (S.translate g) (S.smul_flip g)
  one_smul x := by
    apply Point.ext
    change (fun a : S.sides => (1 : G) • a) '' x.view = x.view
    simp
  mul_smul g h x := by
    apply Point.ext
    change (fun a : S.sides => (g * h) • a) '' x.view =
      (fun a : S.sides => g • a) '' ((fun a : S.sides => h • a) '' x.view)
    simp only [mul_smul, Set.image_image]

/- Translation sends endpoints to the endpoints of translated sides. -/
@[simp] theorem smul_tip (g : G) (a : S.sides) : g • S.tip a = S.tip (g • a) :=
  S.transport_tip (S.translate g) (S.smul_flip g) a

/- Translation sends midpoints to the midpoints of translated sides. -/
@[simp] theorem smul_mid (g : G) (a : S.sides) : g • S.mid a = S.mid (g • a) :=
  S.transport_mid (S.translate g) (S.smul_flip g) a

/- The action by left translation preserves adjacency. -/
instance graphAction : GraphAction G S.graph :=
  ⟨fun g => S.transport_adj (S.translate g) (S.smul_flip g)⟩

/- There are no edge inversions in the subdivided action. -/
theorem noInversions (x y : S.Point) (h : S.graph.Adj x y) (g : G) (hg : g • x = y) :
    g • y ≠ x := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [smul_tip] at hg
    exact (S.tip_ne_mid _ _ hg).elim
  · rw [smul_tip]
    exact S.tip_ne_mid _ _

/- An oriented side is determined by its endpoint and midpoint together. -/
theorem side_unique {a b : S.sides} (ht : S.tip a = S.tip b) (hm : S.mid a = S.mid b) : a = b := by
  have ha := S.self_mem_tip a
  rw [ht, S.tip_view, ← hm] at ha
  exact ha.resolve_right (S.self_notMem_mid a)

/- For a system with finite side stabilizers every edge stabilizer is finite. -/
theorem edge_finite (hp : S.Proper) (x y : S.Point) (h : S.graph.Adj x y) :
    Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G) := by
  have aux (a : S.sides) :
      Finite (stabilizer G (S.tip a) ⊓ stabilizer G (S.mid a) : Subgroup G) := by
    have := hp a
    apply Set.Finite.to_subtype
    apply (Set.toFinite (stabilizer G a.val : Set G)).subset
    rintro g ⟨ht, hm⟩
    change g • S.tip a = S.tip a at ht
    change g • S.mid a = S.mid a at hm
    rw [smul_tip] at ht
    rw [smul_mid] at hm
    exact congrArg Subtype.val (S.side_unique ht hm)
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact aux a
  · rw [inf_comm]; exact aux a

end SplittingSystem

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

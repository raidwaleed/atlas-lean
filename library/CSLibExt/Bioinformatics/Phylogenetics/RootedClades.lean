/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.LabelledRootedTree
import Mathlib.Tactic.Choose

/-!
# Counts and clades of rooted trees on labelled leaves

Choosing two children at every internal vertex gives the vertex bound without assuming
binary branching. Each descent to a child loses at least one label, whereas vertices with
a common descendant lie on the same branch.
-/

open Cslib.Bioinformatics.Phylogenetics Function Relation Set

namespace RootedClades

variable {n : ℕ} {V : Type*} [Finite V] (T : LabelledRootedTree n V)

private lemma unique_parent : Relator.RightUnique (swap T.graph.Adj) := by
  intro w x y hx hy
  have hw : w ≠ T.root := fun h => T.isRootedTree.2.1 x (h ▸ hx)
  exact (T.isRootedTree.2.2.1 w hw).unique hx hy

/-- For a finite rooted tree with leaves labelled bijectively by `Fin n` and at least two
children at each internal vertex, $n$ is positive. The number of internal vertices is at
most $n-1$, and there are at most $2n-1$ vertices in all. With just one label the root is
the only vertex and none are internal. -/
public theorem internal_card_bounds :
    let i := {v : V | ∃ w, T.graph.Adj v w}.ncard
    1 ≤ n ∧ i ≤ n - 1 ∧ Nat.card V ≤ 2 * n - 1 ∧
      (n = 1 → (∀ v : V, v = T.root) ∧ i = 0) := by
  let I := {v : V | ∃ w, T.graph.Adj v w}
  have hleaves : Iᶜ = range T.leaf := by
    ext v
    exact not_exists.trans (T.forall_not_adj_iff v)
  have htotal := ncard_add_ncard_compl I
  rw [hleaves, ncard_range_of_injective T.leaf_injective, Nat.card_fin] at htotal
  -- Select two children at each internal vertex. No child can occur twice.
  choose l r hne hl hr using fun v : I => T.exists_two_children v v.property
  let child (v : I) (b : Bool) := if b then l v else r v
  have hadj (v : I) (b : Bool) : T.graph.Adj v (child v b) := by
    cases b
    · exact hr v
    · exact hl v
  let pick : I × Bool → ↥(({T.root} : Set V)ᶜ) := fun p =>
    ⟨child p.1 p.2, fun h => T.isRootedTree.2.1 p.1
      ((show child p.1 p.2 = T.root from h) ▸ hadj p.1 p.2)⟩
  have hinj : Injective pick := by
    rintro ⟨v, b⟩ ⟨w, c⟩ h
    have heq : child v b = child w c := congrArg Subtype.val h
    have hvw : v = w := Subtype.ext (unique_parent T (heq ▸ hadj v b) (hadj w c))
    subst w
    cases b <;> cases c
    · rfl
    · exact (hne v heq.symm).elim
    · exact (hne v heq).elim
    · rfl
  have hcount := Nat.card_le_card_of_injective pick hinj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_coe_set_eq, ncard_compl, ncard_singleton] at hcount
  have hpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨⟨T.root⟩, inferInstance⟩
  refine ⟨by omega, by change I.ncard ≤ _; omega, by omega, fun hn => ⟨?_, ?_⟩⟩
  · have hone : (univ : Set V).ncard ≤ 1 := by rw [ncard_univ]; omega
    exact fun v => (ncard_le_one_iff_subsingleton.mp hone) (mem_univ v) (mem_univ T.root)
  · change I.ncard = 0
    omega

/-- **Counting internal vertices of a leaf-labelled tree.** In a finite rooted tree whose
leaves carry the $n$ labels bijectively, if every internal vertex has at least two children,
there are at most $n-1$ internal vertices and at most $2n-1$ vertices. For $n=1$ there is
only the root and no internal vertex. The assumption $n\ge 1$ is redundant by
`internal_card_bounds`. The bounds are derived here.

Source: S. Briand, C. Dessimoz, N. El-Mabrouk, and Y. Nevers, *A linear time solution to the
labeled Robinson–Foulds distance problem*, Syst. Biol. 71 (2022), 1391–1403, Notation and
Concepts, p. 1392 (not read; unverified), for the degree convention only: at least three
for a nonroot internal vertex and at least two for an internal root. -/
public theorem internal_card_bounds_of_pos (_hn : 1 ≤ n) :
    let i := {v : V | ∃ w, T.graph.Adj v w}.ncard
    i ≤ n - 1 ∧ Nat.card V ≤ 2 * n - 1 ∧ (n = 1 → (∀ v : V, v = T.root) ∧ i = 0) :=
  (internal_card_bounds T).2

private lemma clade_nonempty (v : V) : (T.clade v).Nonempty := by
  have hrev : (Digraph.mk (swap T.graph.Adj)).IsAcyclic :=
    fun w h => T.isRootedTree.1 w (transGen_swap.mp h)
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp hrev).induction with
  | h v ih =>
    by_cases hv : ∃ w, T.graph.Adj v w
    · obtain ⟨w, hw⟩ := hv
      obtain ⟨i, hi⟩ := ih w hw
      exact ⟨i, (T.mem_clade v i).mpr (.head hw ((T.mem_clade w i).mp hi))⟩
    · obtain ⟨i, rfl⟩ := (T.forall_not_adj_iff v).mp (not_exists.mp hv)
      exact ⟨i, (T.mem_clade _ i).mpr .refl⟩

private lemma comparable {v w : V} {i : Fin n} (hv : i ∈ T.clade v) (hw : i ∈ T.clade w) :
    ReflTransGen T.graph.Adj v w ∨ ReflTransGen T.graph.Adj w v := by
  have h := ReflTransGen.total_of_right_unique (unique_parent T)
    (reflTransGen_swap.mpr ((T.mem_clade w i).mp hw))
    (reflTransGen_swap.mpr ((T.mem_clade v i).mp hv))
  exact h.imp reflTransGen_swap.mp reflTransGen_swap.mp

private lemma clade_subset {v w : V} (h : ReflTransGen T.graph.Adj v w) :
    T.clade w ⊆ T.clade v := by
  intro i hi
  exact (T.mem_clade v i).mpr (h.trans ((T.mem_clade w i).mp hi))

private lemma child_card_lt {v w : V} (h : T.graph.Adj v w) :
    (T.clade w).card < (T.clade v).card := by
  -- A path between two different children would have to return through their parent.
  have siblings {x y : V} (hx : T.graph.Adj v x) (hy : T.graph.Adj v y)
      (p : ReflTransGen T.graph.Adj x y) : x = y := by
    rcases p.cases_tail with hxy | ⟨z, hxz, hzy⟩
    · exact hxy.symm
    · have hz : z = v := unique_parent T hzy hy
      exact (T.isRootedTree.1 v (.head' hx (hz ▸ hxz))).elim
  obtain ⟨u, hu, hne⟩ : ∃ u, T.graph.Adj v u ∧ u ≠ w := by
    obtain ⟨x, y, hxy, hx, hy⟩ := T.exists_two_children v ⟨w, h⟩
    by_cases he : x = w
    · exact ⟨y, hy, he ▸ hxy.symm⟩
    · exact ⟨x, hx, he⟩
  obtain ⟨i, hi⟩ := clade_nonempty T u
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (clade_subset T (.single h))).mpr
    ⟨i, clade_subset T (.single hu) hi, fun hw => ?_⟩
  exact hne ((comparable T hi hw).elim (siblings hu h) fun p => (siblings h hu p).symm)

/-- In a finite rooted tree whose leaves carry the labels `Fin n` bijectively and whose
internal vertices each have at least two children, the sets of descendant leaf labels
distinguish vertices. Leaves give singletons, and the clades of size at least two are
exactly the internal clades, one per internal vertex. The root carries the full clade,
which is nontrivial if the root is internal. With one label the root is a leaf and the
set of nontrivial clades is empty. -/
public theorem clade_injective_and_card :
    let I := {v : V | ∃ w, T.graph.Adj v w}
    Injective T.clade ∧ (∀ i, T.clade (T.leaf i) = {i}) ∧
    (∀ v ∈ I, 2 ≤ (T.clade v).card) ∧ T.nontrivialClades = T.clade '' I ∧
    T.nontrivialClades = {s | (∃ v, T.clade v = s) ∧ 2 ≤ s.card} ∧
    T.nontrivialClades.ncard = I.ncard ∧ T.clade T.root = Finset.univ ∧
    (T.root ∈ I → Finset.univ ∈ T.nontrivialClades) ∧
    (n = 1 → T.root ∈ range T.leaf ∧ T.nontrivialClades = ∅) := by
  let I := {v : V | ∃ w, T.graph.Adj v w}
  have heq {v w : V} (h : ReflTransGen T.graph.Adj v w) (he : T.clade v = T.clade w) :
      v = w := by
    rcases h.cases_head with e | ⟨u, hu, p⟩
    · exact e
    · have hlt := (Finset.card_le_card (clade_subset T p)).trans_lt (child_card_lt T hu)
      exact (hlt.ne (congrArg Finset.card he.symm)).elim
  have hinj : Injective T.clade := by
    intro v w h
    obtain ⟨i, hi⟩ := clade_nonempty T v
    exact (comparable T hi (h ▸ hi : i ∈ T.clade w)).elim
      (fun p => heq p h) fun p => (heq p h.symm).symm
  have hleaf (i : Fin n) : T.clade (T.leaf i) = {i} := by
    have h := (T.forall_not_adj_iff _).mpr (mem_range_self (f := T.leaf) i)
    ext j
    rw [T.mem_clade, reflTransGen_iff_eq h, T.leaf_injective.eq_iff, Finset.mem_singleton]
  have hcard (v : V) (hv : v ∈ I) : 2 ≤ (T.clade v).card := by
    obtain ⟨w, hw⟩ := hv
    have hwpos : 1 ≤ (T.clade w).card := Finset.card_pos.mpr (clade_nonempty T w)
    exact hwpos.trans_lt (child_card_lt T hw)
  have himage : T.nontrivialClades = T.clade '' I := by
    ext s
    exact T.mem_nontrivialClades s
  have hroot : T.clade T.root = Finset.univ := by
    exact Finset.eq_univ_of_forall fun i => (T.mem_clade _ i).mpr (T.isRootedTree.2.2.2 _)
  refine ⟨hinj, hleaf, hcard, himage, ?_, himage ▸ ncard_image_of_injective I hinj,
    hroot, ?_, ?_⟩
  · ext s
    rw [T.mem_nontrivialClades, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, hcard v hv⟩
    · rintro ⟨⟨v, rfl⟩, hs⟩
      refine ⟨v, ?_, rfl⟩
      by_contra hv
      obtain ⟨i, rfl⟩ := (T.forall_not_adj_iff v).mp (not_exists.mp hv)
      simp [hleaf] at hs
  · intro hr
    exact (T.mem_nontrivialClades _).mpr ⟨T.root, hr, hroot⟩
  · intro hn
    have hI : I = ∅ := (ncard_eq_zero (toFinite I)).mp ((internal_card_bounds T).2.2.2 hn).2
    refine ⟨(T.forall_not_adj_iff _).mp ?_, by rw [himage, hI, image_empty]⟩
    exact fun w hw => (show T.root ∉ I by simp [hI]) ⟨w, hw⟩

/-- **Clades distinguish vertices in a rooted tree without unary vertices.** Let a finite
rooted tree have $n$ leaves labelled bijectively and at least two children per internal
vertex. A clade contains the labels of the descendant leaves, counting each vertex as its
own descendant. Distinct vertices have distinct clades. Each leaf gives its singleton and
each internal vertex gives at least two labels. The nontrivial clades are precisely these
internal clades and are equinumerous with the internal vertices. The root gives all labels,
so this full clade is nontrivial when the root is internal. For $n=1$ the root is a leaf and
there are no nontrivial clades. The stated hypothesis $n\ge 1$ follows from
`internal_card_bounds`. The clade conclusions are derived here.

Source: S. Briand, C. Dessimoz, N. El-Mabrouk, and Y. Nevers, *A linear time solution to the
labeled Robinson–Foulds distance problem*, Syst. Biol. 71 (2022), 1391–1403, Notation and
Concepts, p. 1392 (not read; unverified), for the degree convention only: at least three
for a nonroot internal vertex and at least two for an internal root. -/
public theorem clade_injective_and_card_of_pos (_hn : 1 ≤ n) :
    let I := {v : V | ∃ w, T.graph.Adj v w}
    Injective T.clade ∧ (∀ i, T.clade (T.leaf i) = {i}) ∧
    (∀ v ∈ I, 2 ≤ (T.clade v).card) ∧ T.nontrivialClades = T.clade '' I ∧
    T.nontrivialClades = {s | (∃ v, T.clade v = s) ∧ 2 ≤ s.card} ∧
    T.nontrivialClades.ncard = I.ncard ∧ T.clade T.root = Finset.univ ∧
    (T.root ∈ I → Finset.univ ∈ T.nontrivialClades) ∧
    (n = 1 → T.root ∈ range T.leaf ∧ T.nontrivialClades = ∅) :=
  clade_injective_and_card T

end RootedClades

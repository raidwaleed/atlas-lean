/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanIsCyclesCount

/-!
# Faithful region count for cactus graphs

Removing a leaf edge changes neither the face count nor the face-region count. A cactus here is a
graph reduced to the empty graph by repeatedly deleting leaf edges or a cycle of a union of cycles
(`jgc_IsCactus`). Forests and unions of cycles are cacti, and for cacti the region count equals the
face count, giving the faithful discrete Jordan statement. A unit square with a pendant edge is an
example that is not a union of cycles.

## Main definitions

* `StatMech.Lattice.jgc_IsCactus K`: `K` reduces to the empty graph by deleting leaf edges and
  cycles.
* `StatMech.Lattice.jgc_pend_emb`, `StatMech.Lattice.jgc_pend_G`, `StatMech.Lattice.jgc_pend_P`,
  `StatMech.Lattice.jgc_pend_core`: the unit square with a pendant edge, and its square core.

## Main results

* `StatMech.Lattice.jgc_faceCount_deleteLeaf`, `StatMech.Lattice.jgc_tc_deleteLeaf`: deleting a leaf
  edge keeps face count and region count.
* `StatMech.Lattice.jgc_faithfulDiscreteJordan`: `whc_FaithfulDiscreteJordan P` for cacti.
* `StatMech.Lattice.jgc_isCactus_of_isCycles`, `StatMech.Lattice.jgc_isCactus_of_isAcyclic`: unions
  of cycles and forests are cacti.
* `StatMech.Lattice.jgc_faithfulDiscreteJordan_pendantSquare`: the pendant square example.
-/

@[expose] public section

open SimpleGraph Set

namespace StatMech

namespace Lattice

theorem jgc_leaf_deleteEdges_isolated {V : Type*} {K : SimpleGraph V} {x z : V}
    (huniq : ∀ w, K.Adj x w → w = z) :
    ∀ w, ¬ (K.deleteEdges {s(x, z)}).Adj x w := by
  intro w hadjw
  rw [deleteEdges_adj] at hadjw
  obtain ⟨hKxw, hnotin⟩ := hadjw
  have hwz : w = z := huniq w hKxw
  subst hwz
  exact hnotin (by rw [Set.mem_singleton_iff])

theorem jgc_leaf_not_reachable {V : Type*} {K : SimpleGraph V} {x z : V} (hadj : K.Adj x z)
    (huniq : ∀ w, K.Adj x w → w = z) :
    ¬ (K.deleteEdges {s(x, z)}).Reachable x z := by
  have hxz : x ≠ z := K.ne_of_adj hadj
  rintro ⟨wk⟩
  have hxiso := jgc_leaf_deleteEdges_isolated huniq
  cases wk with
  | nil => exact hxz rfl
  | cons hh _ => exact hxiso _ hh

theorem jgc_faceCount_deleteLeaf {V : Type*} [Finite V] (K : SimpleGraph V)
    {x z : V} (hadj : K.Adj x z) (huniq : ∀ w, K.Adj x w → w = z) :
    faceCount (K.deleteEdges {s(x, z)}) = faceCount K := by
  classical
  have hmem : s(x, z) ∈ K.edgeSet := by rwa [SimpleGraph.mem_edgeSet]
  exact (faceCount_deleteEdges_of_isBridge K hmem (jgc_leaf_not_reachable hadj huniq)).1

theorem jgc_tc_deleteLeaf (P : PlanarZ2Subgraph) (K : SimpleGraph P.V) (hKle : K ≤ P.G)
    {x z : P.V} (hadj : K.Adj x z) (huniq : ∀ w, K.Adj x w → w = z) :
    jic_tc P (K.deleteEdges {s(x, z)}) = jic_tc P K := by
  classical
  set K' := K.deleteEdges {s(x, z)} with hK'
  have hmem : s(x, z) ∈ K.edgeSet := by rwa [SimpleGraph.mem_edgeSet]
  have hKeq : K = K' ⊔ edge x z := deleteEdges_sup_edge_eq K x z hmem
  have hxz : x ≠ z := K.ne_of_adj hadj
  have hiso : ∀ w, ¬ K'.Adj x w := jgc_leaf_deleteEdges_isolated huniq
  have hlat : (hypercubicLattice 2).Adj (P.emb x) (P.emb z) := P.isSub (hKle hadj)
  have hkeep := jic_tc_sup_edge_keep P K' hxz hlat hiso
  rw [hKeq, hkeep]

/-- `K` reduces to the empty graph by repeatedly deleting a leaf edge or, when `K` is a union of
cycles, one of its cycles. -/
inductive jgc_IsCactus {V : Type*} : SimpleGraph V → Prop where
  | bot : jgc_IsCactus (⊥ : SimpleGraph V)
  | leaf {K : SimpleGraph V} {x z : V} (hadj : K.Adj x z) (huniq : ∀ w, K.Adj x w → w = z)
      (hrec : jgc_IsCactus (K.deleteEdges {s(x, z)})) : jgc_IsCactus K
  | cycle {K : SimpleGraph V} (hcyc : K.IsCycles) {v : V} (p : K.Walk v v) (hp : p.IsCycle)
      (hrec : jgc_IsCactus (K.deleteEdges p.toSubgraph.edgeSet)) : jgc_IsCactus K

theorem jgc_tc_eq_faceCount (P : PlanarZ2Subgraph) :
    ∀ {K : SimpleGraph P.V}, jgc_IsCactus K → K ≤ P.G → jic_tc P K = faceCount K := by
  classical
  have : Finite P.V := P.finV
  have : DecidableEq P.V := P.decV
  intro K hcac
  induction hcac with
  | bot =>
    intro _
    have : Subsingleton (hypercubicLattice 2).ConnectedComponent :=
      Preconnected.subsingleton_connectedComponent hypercubicLattice_two_reachable
    have : Nonempty (hypercubicLattice 2).ConnectedComponent :=
      ⟨(hypercubicLattice 2).connectedComponentMk 0⟩
    unfold jic_tc
    rw [jei_pushGraph_bot, jfc_whb_bot, Nat.card_unique]
    simp [faceCount, nullity, card_components_bot]
  | @leaf K x z hadj huniq hrec ih =>
    intro hKle
    have hK'le : K.deleteEdges {s(x, z)} ≤ P.G := (deleteEdges_le _).trans hKle
    have ihK' := ih hK'le
    rw [← jgc_tc_deleteLeaf P K hKle hadj huniq, ihK', jgc_faceCount_deleteLeaf K hadj huniq]
  | @cycle K hcyc v p hp hrec ih =>
    intro hKle
    have hlfK : SimpleGraph.LocallyFinite K := fun w => Fintype.ofFinite _
    have hK'le : K.deleteEdges p.toSubgraph.edgeSet ≤ P.G := (deleteEdges_le _).trans hKle
    have ihK' := ih hK'le
    have hreg := jic_tc_deleteCycle P K hKle hcyc p hp
    have hface := jvp_faceCount_deleteCycle K hcyc p hp
    rw [hreg, ihK']; omega

theorem jgc_total_count (P : PlanarZ2Subgraph) (hcac : jgc_IsCactus P.G) :
    Nat.card (whb_faceRegion (imageGraph P)).ConnectedComponent = faceCount P.G := by
  have h := jgc_tc_eq_faceCount P hcac le_rfl
  unfold jic_tc at h
  rwa [jei_pushGraph_G P] at h

theorem jgc_faithfulRegionCount_eq_nullity (P : PlanarZ2Subgraph) (hcac : jgc_IsCactus P.G) :
    whc_faithfulRegionCount P = nullity P.G := by
  have htot := jgc_total_count P hcac
  have hcard := jfc_whb_bounded_add_one_eq_card P
  rw [htot, faceCount] at hcard
  omega

theorem jgc_faithfulDiscreteJordan (P : PlanarZ2Subgraph) (hcac : jgc_IsCactus P.G) :
    whc_FaithfulDiscreteJordan P := by
  classical
  have : Finite (whb_faceRegion (imageGraph P)).ConnectedComponent :=
    jfc_whb_regionComponents_finite (imageGraph P) (Set.toFinite (imageGraph P).edgeSet)
  have heq : whc_faithfulRegionCount P = nullity P.G :=
    jgc_faithfulRegionCount_eq_nullity P hcac
  unfold whc_faithfulRegionCount at heq
  exact ⟨Finite.equivFinOfCardEq heq⟩

/-- On a finite vertex type, every graph satisfying `Q` is a cactus, provided that each graph `K`
satisfying `Q` with an edge `a b` has some graph `K'` satisfying `Q` with fewer edges such that
`K'` being a cactus implies `K` is one. -/
private theorem jgc_isCactus_of_edge_step {V : Type*} [Finite V] (Q : SimpleGraph V → Prop)
    (hstep : ∀ K : SimpleGraph V, Q K → ∀ a b, K.Adj a b → ∃ K' : SimpleGraph V, Q K' ∧
      K'.edgeSet.ncard < K.edgeSet.ncard ∧ (jgc_IsCactus K' → jgc_IsCactus K))
    (K : SimpleGraph V) (hK : Q K) : jgc_IsCactus K := by
  generalize hn : K.edgeSet.ncard = n
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hz | hpos
    · subst hz
      have hempty : K.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite K.edgeSet)).mp hn
      have hbot : K = ⊥ := by rw [← edgeSet_eq_empty]; exact hempty
      subst hbot; exact jgc_IsCactus.bot
    · have hne : K.edgeSet.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), hn]; exact hpos
      obtain ⟨e, he⟩ := hne
      obtain ⟨a, b⟩ := e
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨K', hK', hlt, himp⟩ := hstep K hK a b he
      exact himp (ih _ (by omega) K' hK' rfl)

theorem jgc_isCactus_of_isCycles {V : Type*} [Finite V]
    (K : SimpleGraph V) (hcyc : K.IsCycles) : jgc_IsCactus K := by
  classical
  have : Fintype V := Fintype.ofFinite _
  refine jgc_isCactus_of_edge_step IsCycles (fun K hcyc a b he => ?_) K hcyc
  have hlfK : SimpleGraph.LocallyFinite K := fun w => Fintype.ofFinite _
  have hnbr : (K.neighborSet a).Nonempty := ⟨b, he⟩
  obtain ⟨p, hpc, _⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (v := a) (c := K.connectedComponentMk a) rfl hnbr
  exact ⟨K.deleteEdges p.toSubgraph.edgeSet, jvp_isCycles_deleteCycle_isCycles hcyc p hpc,
    jvp_ncard_deleteCycle_lt p hpc, jgc_IsCactus.cycle hcyc p hpc⟩

theorem jgc_isCactus_of_isAcyclic {V : Type*} [Finite V]
    (K : SimpleGraph V) (hacyc : K.IsAcyclic) : jgc_IsCactus K := by
  classical
  have : Fintype V := Fintype.ofFinite _
  refine jgc_isCactus_of_edge_step IsAcyclic (fun K hacyc a b he => ?_) K hacyc
  set C := K.connectedComponentMk a
  have : Nontrivial C := ⟨⟨a, rfl⟩, ⟨b, C.mem_supp_of_adj_mem_supp rfl he⟩,
    fun h => he.ne (Subtype.ext_iff.mp h)⟩
  obtain ⟨u, hu⟩ := (hacyc.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hu
  obtain ⟨z, hz⟩ := hu
  have hadj_iff : ∀ w, C.toSimpleGraph.Adj u w ↔ w = z := fun w => by
    rw [← mem_neighborFinset, hz, Finset.mem_singleton]
  have hadjuz : K.Adj ↑u ↑z := (hadj_iff z).mpr rfl
  have huniq : ∀ w, K.Adj ↑u w → w = ↑z := fun w hw =>
    Subtype.ext_iff.mp ((hadj_iff ⟨w, C.mem_supp_of_adj_mem_supp u.2 hw⟩).mp hw)
  refine ⟨K.deleteEdges {s(↑u, ↑z)}, hacyc.anti (deleteEdges_le _), ?_,
    jgc_IsCactus.leaf hadjuz huniq⟩
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_lt_of_mem hadjuz (Set.toFinite _)

/-- The corners of the unit square together with the site `(-1, 0)`. -/
def jgc_pend_emb (i : Fin 5) : Site 2 :=
  match i with
  | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![1, 1] | 3 => ![0, 1] | 4 => ![-1, 0]

theorem jgc_pend_emb_inj : Function.Injective jgc_pend_emb := by decide +kernel

/-- Adjacency of the 4-cycle on `0, 1, 2, 3` with the pendant edge `{0, 4}`, as a Boolean
relation. -/
def jgc_pend_rel (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) || (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 0 && j == 4) || (i == 4 && j == 0)

/-- The 4-cycle with a pendant edge, on `Fin 5`. -/
def jgc_pend_G : SimpleGraph (Fin 5) where
  Adj i j := jgc_pend_rel i j
  symm := ⟨by intro i j h; revert h; revert i j; decide⟩
  loopless := ⟨by intro i h; revert h; revert i; decide⟩

@[simp] theorem jgc_pend_G_adj (i j : Fin 5) : jgc_pend_G.Adj i j ↔ jgc_pend_rel i j := Iff.rfl

theorem jgc_pend_isSub : ∀ ⦃i j : Fin 5⦄, jgc_pend_G.Adj i j →
    (hypercubicLattice 2).Adj (jgc_pend_emb i) (jgc_pend_emb j) := by
  intro i j h
  rw [jgc_pend_G_adj] at h
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  revert h; fin_cases i <;> fin_cases j <;> simp [jgc_pend_rel, jgc_pend_emb]

/-- The unit square with a pendant edge as a `PlanarZ2Subgraph`. -/
noncomputable def jgc_pend_P : PlanarZ2Subgraph where
  V := Fin 5
  finV := inferInstance
  decV := inferInstance
  G := jgc_pend_G
  emb := ⟨jgc_pend_emb, jgc_pend_emb_inj⟩
  isSub := jgc_pend_isSub

/-- The 4-cycle on `0, 1, 2, 3` inside `Fin 5`. -/
def jgc_pend_core : SimpleGraph (Fin 5) where
  Adj i j :=
    ((i == 0 && j == 1) || (i == 1 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) ||
     (i == 2 && j == 3) || (i == 3 && j == 2) || (i == 3 && j == 0) || (i == 0 && j == 3) : Bool)
  symm := ⟨by intro i j h; revert h; revert i j; decide⟩
  loopless := ⟨by intro i h; revert h; revert i; decide⟩

@[simp] theorem jgc_pend_core_adj (i j : Fin 5) : jgc_pend_core.Adj i j ↔
    ((i == 0 && j == 1) || (i == 1 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) ||
     (i == 2 && j == 3) || (i == 3 && j == 2) || (i == 3 && j == 0) || (i == 0 && j == 3) : Bool) :=
  Iff.rfl

theorem jgc_pend_leaf_uniq : ∀ w, jgc_pend_G.Adj 4 w → w = 0 := by
  intro w h; rw [jgc_pend_G_adj] at h; revert h; fin_cases w <;> simp [jgc_pend_rel]

theorem jgc_pend_leaf_adj : jgc_pend_G.Adj 4 0 := by rw [jgc_pend_G_adj]; decide

theorem jgc_pend_delete_eq_core :
    jgc_pend_G.deleteEdges {s((4 : Fin 5), 0)} = jgc_pend_core := by
  ext i j
  rw [deleteEdges_adj, jgc_pend_G_adj, jgc_pend_core_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  revert i j; decide

theorem jgc_pend_core_isCycles : jgc_pend_core.IsCycles := by
  have key : ∀ v w, jgc_pend_core.Adj v w →
      ∃ x y, x ≠ y ∧ ∀ j, jgc_pend_core.Adj v j ↔ j = x ∨ j = y := by
    simp only [jgc_pend_core_adj]; decide
  rintro v ⟨w, hw⟩
  obtain ⟨x, y, hxy, h⟩ := key v w hw
  exact Set.ncard_eq_two.mpr ⟨x, y, hxy, Set.ext h⟩

theorem jgc_pend_isCactus : jgc_IsCactus jgc_pend_G := by
  refine jgc_IsCactus.leaf jgc_pend_leaf_adj jgc_pend_leaf_uniq ?_
  rw [jgc_pend_delete_eq_core]
  exact jgc_isCactus_of_isCycles jgc_pend_core jgc_pend_core_isCycles

theorem jgc_pend_not_isCycles : ¬ jgc_pend_G.IsCycles := by
  intro hcyc
  have key : ∀ x y : Fin 5, ¬ ∀ j, jgc_pend_rel 0 j ↔ j = x ∨ j = y := by decide
  obtain ⟨x, y, -, h⟩ := Set.ncard_eq_two.mp (hcyc (v := 0) ⟨1, rfl⟩)
  exact key x y (Set.ext_iff.mp h)

theorem jgc_faithfulDiscreteJordan_pendantSquare : whc_FaithfulDiscreteJordan jgc_pend_P :=
  jgc_faithfulDiscreteJordan jgc_pend_P jgc_pend_isCactus

end Lattice

end StatMech

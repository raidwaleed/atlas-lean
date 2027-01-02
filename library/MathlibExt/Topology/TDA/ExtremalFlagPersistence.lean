/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Topology.TDA.FlagBettiUpperBound
import MathlibExt.Topology.TDA.RipsJoiningTree
import MathlibExt.Topology.TDA.SingleEdgeBirth

/-!
# Extremal first Betti numbers and Rips birth counts

At a component-joining edge, summing the boundary of a cycle over one old component
shows that the new edge has coefficient zero. Thus a positive birth needs a relative
neighborhood edge outside the joining tree.
-/

open MathlibExt.Topology.TDA MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Finset Matrix

namespace WantedExt.Topology.TDA

variable {n : ℕ}

-- The row of the simplicial boundary indexed by vertex `i`.
private def vertexFace (H : SimpleGraph (Fin n)) (i : Fin n) : facesOfCard (flagFaces H) 1 :=
  ⟨({i} : Finset (Fin n)).map Fin.valEmbedding, mem_filter.mpr
    ⟨(mem_flagFaces_map_val_iff ..).mpr (by simp), by simp⟩⟩

-- The weighted sum of the rows in an oriented edge column is the endpoint difference.
private lemma weighted_column (H : SimpleGraph (Fin n)) (w : Fin n → ℚ)
    (e : facesOfCard (flagFaces H) 2) {i j : Fin n} (hij : i < j)
    (he : e.val = ({i, j} : Finset (Fin n)).map Fin.valEmbedding) :
    (∑ k, w k * boundaryMatrix (flagFaces H) 1 (vertexFace H k) e) = w j - w i := by
  have h : i.val < j.val := hij
  simp [boundaryMatrix, vertexFace, he, h.ne, erase_insert_of_ne, filter_insert,
    filter_singleton, h, not_lt_of_ge h.le, ← Fin.ext_iff, mul_add, mul_ite,
    sum_add_distrib, sub_eq_add_neg]

-- A cycle has zero coefficient on the sole edge across which a vertex weight changes.
private lemma cycle_zero_of_cut (H : SimpleGraph (Fin n)) (w : Fin n → ℚ)
    (e : facesOfCard (flagFaces H) 2) {a b : Fin n} (hab : a < b)
    (he : e.val = ({a, b} : Finset (Fin n)).map Fin.valEmbedding) (hw : w b ≠ w a)
    (hrest : ∀ f : facesOfCard (flagFaces H) 2, f ≠ e → ∀ {i j : Fin n}, i < j →
      f.val = ({i, j} : Finset (Fin n)).map Fin.valEmbedding → w j = w i)
    (z : LinearMap.ker (boundaryMatrix (flagFaces H) 1).mulVecLin) : z.val e = 0 := by
  classical
  let B := (boundaryMatrix (flagFaces H) 1).submatrix (vertexFace H) id
  have hz : B *ᵥ z.val = 0 := funext fun k ↦ congrFun (LinearMap.mem_ker.mp z.property)
    (vertexFace H k)
  have h : (w ᵥ* B) ⬝ᵥ z.val = 0 := by rw [← dotProduct_mulVec, hz, dotProduct_zero]
  change ∑ f, (w ᵥ* B) f * z.val f = 0 at h
  rw [sum_eq_single_of_mem e (mem_univ _)] at h
  · have hcol : (w ᵥ* B) e = w b - w a := weighted_column H w e hab he
    exact (mul_eq_zero.mp h).resolve_left (hcol ▸ sub_ne_zero.mpr hw)
  · intro f _ hfe
    obtain ⟨i, j, hij, hf⟩ := exists_lt_of_flagEdge f
    have hcol : (w ᵥ* B) f = w j - w i := weighted_column H w f hij hf
    rw [hcol, hrest f hfe hij hf, sub_self, zero_mul]

-- If every cycle is already supported on old edges, the birth quotient is trivial.
private lemma birth_zero_of_supported (K J : Finset (Finset ℕ))
    (h : ∀ (z : LinearMap.ker (boundaryMatrix J 1).mulVecLin) (e : facesOfCard J 2),
      e.val ∉ K → z.val e = 0) : oneBirthMultiplicity K J = 0 := by
  apply (Module.finrank_eq_zero_iff_of_free ℚ _).mpr
  refine Submodule.Quotient.subsingleton_iff.mpr (top_unique (le_sup_of_le_left ?_))
  exact fun z _ ↦ (Submodule.mem_iInf _).mpr fun e ↦ (Submodule.mem_iInf _).mpr (h z e)

-- A two-vertex face records exactly adjacency of its distinct endpoints.
private lemma pair_mem (G : SimpleGraph (Fin n)) {i j : Fin n} (hij : i < j) :
    ({i, j} : Finset (Fin n)).map Fin.valEmbedding ∈ flagFaces G ↔ G.Adj i j := by
  rw [mem_flagFaces_map_val_iff]
  simp [hij.ne]

section DistinctDistances

variable {X : Type*} [MetricSpace X] (p : Fin n ↪ X)
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2})

include hd

-- Only the new edge crosses the cut defined by the old component of `a`.
private lemma joining_birth_zero {a b : Fin n} (hab : a < b) (hj : (ripsJoiningGraph p).Adj a b) :
    let r := dist (p a) (p b)
    oneBirthMultiplicity (flagFaces (strictRipsGraph p r))
      (flagFaces ((ripsGraph r : SimpleGraph X).comap p)) = 0 := by
  classical
  let r := dist (p a) (p b)
  let G := strictRipsGraph p r
  let H := (ripsGraph r : SimpleGraph X).comap p
  let w (k : Fin n) : ℚ := if G.Reachable a k then 1 else 0
  have hdiff : w b ≠ w a := by simp [w, show ¬ G.Reachable a b from hj]
  apply birth_zero_of_supported
  intro z e hnew
  have classify (f : facesOfCard (flagFaces H) 2) {i j : Fin n} (hij : i < j)
      (hf : f.val = ({i, j} : Finset (Fin n)).map Fin.valEmbedding) :
      G.Adj i j ∨ f.val = ({a, b} : Finset (Fin n)).map Fin.valEmbedding := by
    have h := (pair_mem H hij).mp (hf ▸ (mem_filter.mp f.property).1)
    rcases lt_or_eq_of_le h.2 with hlt | heq
    · exact Or.inl ⟨hij.ne, hlt⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd (x₁ := (i, j)) (x₂ := (a, b)) hij hab heq)
      exact Or.inr hf
  have he : e.val = ({a, b} : Finset (Fin n)).map Fin.valEmbedding := by
    obtain ⟨i, j, hij, hf⟩ := exists_lt_of_flagEdge e
    exact (classify e hij hf).resolve_left fun h ↦ hnew (hf ▸ (pair_mem G hij).mpr h)
  apply cycle_zero_of_cut H w e hab he hdiff _ z
  intro f hfe i j hij hf
  have h := (classify f hij hf).resolve_right fun eqn ↦ hfe (Subtype.ext (eqn.trans he.symm))
  have same : G.Reachable a j ↔ G.Reachable a i :=
    ⟨fun t ↦ t.trans h.symm.reachable, fun t ↦ t.trans h.reachable⟩
  simp only [w, same]

open scoped Classical in
-- Only relative neighborhood edges outside the joining tree can contribute at a stage.
private lemma birth_le_remaining_indicator {a b : Fin n} (hab : a < b) :
    let r := dist (p a) (p b)
    oneBirthMultiplicity (flagFaces (strictRipsGraph p r))
      (flagFaces ((ripsGraph r : SimpleGraph X).comap p)) ≤
      if (relativeNeighborhoodGraph p \ ripsJoiningGraph p).Adj a b then 1 else 0 := by
  classical
  have hs := oneBirthMultiplicity_rips_single_distance p hd hab
  split_ifs with h
  · exact hs.1
  · apply Nat.le_of_eq
    by_cases hj : (ripsJoiningGraph p).Adj a b
    · exact joining_birth_zero p hd hab hj
    · apply hs.2
      by_contra htri
      exact h ⟨⟨hab.ne, htri⟩, hj⟩

-- Sum over increasing pairs, then forget their orientation to count unordered edges.
private lemma pair_count_le_remaining : ripsOnePairCount p ≤
    (relativeNeighborhoodGraph p \ ripsJoiningGraph p).edgeSet.ncard := by
  classical
  let G := relativeNeighborhoodGraph p \ ripsJoiningGraph p
  let pairs := (univ : Finset (Fin n × Fin n)).filter (fun e ↦ e.1 < e.2)
  change (∑ r ∈ pairs.image (fun e ↦ dist (p e.1) (p e.2)), _) ≤ _
  rw [sum_image (s := pairs) (hd.mono fun _ he ↦ (mem_filter.mp he).2)]
  calc
    _ ≤ ∑ e ∈ pairs, if G.Adj e.1 e.2 then 1 else 0 :=
      sum_le_sum fun e he ↦ birth_le_remaining_indicator p hd (mem_filter.mp he).2
    _ ≤ G.edgeSet.ncard := by
      rw [sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun e ↦ s(e.1, e.2)) (fun _ he ↦ (mem_filter.mp he).2) ?_
      intro e he f hf eqn
      rcases Sym2.mk_eq_mk_iff.mp eqn with h | rfl
      · exact h
      · simp only [pairs, mem_coe, mem_filter, mem_univ, true_and] at he hf
        exact (lt_asymm he.1 hf.1).elim

-- The remaining edges are bounded by the cycle rank of the triangle-free neighborhood graph.
private lemma rips_count_le_bound (hn : 0 < n) : (ripsOnePairCount p : ℤ) ≤ flagPairBound n := by
  let R := relativeNeighborhoodGraph p
  let T := ripsJoiningGraph p
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : 0 < Nat.card R.ConnectedComponent := Nat.card_pos
  have htree : (R \ T).edgeSet.ncard + (n - 1) = R.edgeSet.ncard :=
    (ripsRemainingEdges_count p hn hd).1
  calc
    (ripsOnePairCount p : ℤ) ≤ ((R \ T).edgeSet.ncard : ℤ) := by
      exact_mod_cast pair_count_le_remaining p hd
    _ ≤ flagBettiOne R := by
      rw [flagBettiOne_of_cliqueFree_three R (relativeNeighborhoodGraph_cliqueFree_three p hd),
        Nat.card_coe_set_eq]
      omega
    _ ≤ flagPairBound n := flagBettiOne_le_flagPairBound n hn R

end DistinctDistances

/-- On `n ≥ 1` vertices, the first Betti number of every graph's flag complex is at most
`⌊n/2⌋⌈n/2⌉ − (n−1)`, and the balanced complete bipartite graph attains this value. For
an injectively labelled Euclidean cloud with distinct distances on unordered pairs of
points, the same expression bounds the total multiplicity of positive-length degree-one
Rips bars. The cloud's ambient dimension is arbitrary.

Source: Aslam, Ardanza-Trevijano, Xiong, Arsuaga and Sazdanović, *Entropy* 24 (2022),
896, §3, Propositions 3 and 4, https://doi.org/10.3390/e24070896. (not read; unverified) -/
public theorem extremalFlagBettiOne_and_ripsOnePairCount (n : ℕ) (hn : 0 < n) :
    (∀ G : SimpleGraph (Fin n), flagBettiOne G ≤ flagPairBound n) ∧
    flagBettiOne (balancedFlagGraph n) = flagPairBound n ∧
    ∀ (d : ℕ) (p : Fin n ↪ EuclideanSpace ℝ (Fin d)),
      Set.InjOn (fun e : Fin n × Fin n => dist (p e.1) (p e.2)) {e | e.1 < e.2} →
      (ripsOnePairCount p : ℤ) ≤ flagPairBound n :=
  ⟨flagBettiOne_le_flagPairBound n hn, flagBettiOne_balancedFlagGraph n hn,
    fun _ p hd ↦ rips_count_le_bound p hd hn⟩

end WantedExt.Topology.TDA

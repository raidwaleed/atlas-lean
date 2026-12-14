/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsComplete
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Phylogenetics.FewReticulationNetworkCountsComplete`

Covers all nine public theorems with concrete positive instances and negative boundary checks.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsComplete

open Digraph.SecondNeighborhood (outDegree)
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

/-! ### Helper concrete digraphs -/

/-- A 3-vertex binary cherry: root `0` with leaf children `1` and `2`. -/
private def cherryDigraph : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ (v = 1 ∨ v = 2)

private lemma cherry_inDegree :
    inDegree cherryDigraph 0 = 0 ∧
    inDegree cherryDigraph 1 = 1 ∧
    inDegree cherryDigraph 2 = 1 := by
  classical
  have h0 : inDegree cherryDigraph 0 = 0 := by
    unfold inDegree
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun u : Fin 3 => cherryDigraph.Adj u 0) = ∅ := by
      ext u; fin_cases u <;> simp [cherryDigraph]
    rw [this]; rfl
  have h1 : inDegree cherryDigraph 1 = 1 := by
    unfold inDegree
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun u : Fin 3 => cherryDigraph.Adj u 1) = {0} := by
      ext u; fin_cases u <;> simp [cherryDigraph]
    rw [this]; rfl
  have h2 : inDegree cherryDigraph 2 = 1 := by
    unfold inDegree
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun u : Fin 3 => cherryDigraph.Adj u 2) = {0} := by
      ext u; fin_cases u <;> simp [cherryDigraph]
    rw [this]; rfl
  exact ⟨h0, h1, h2⟩

private lemma cherry_outDegree :
    outDegree cherryDigraph 0 = 2 ∧
    outDegree cherryDigraph 1 = 0 ∧
    outDegree cherryDigraph 2 = 0 := by
  classical
  have h0 : outDegree cherryDigraph 0 = 2 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood cherryDigraph 0 =
        ({1, 2} : Finset (Fin 3)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, cherryDigraph]
    rw [this, Set.ncard_coe_finset]; rfl
  have h1 : outDegree cherryDigraph 1 = 0 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood cherryDigraph 1 =
        (∅ : Finset (Fin 3)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, cherryDigraph]
    rw [this, Set.ncard_coe_finset]; rfl
  have h2 : outDegree cherryDigraph 2 = 0 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood cherryDigraph 2 =
        (∅ : Finset (Fin 3)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, cherryDigraph]
    rw [this, Set.ncard_coe_finset]; rfl
  exact ⟨h0, h1, h2⟩

private lemma cherry_isNetwork : IsNetwork cherryDigraph 0 := by
  refine ⟨?_, ?_, cherry_inDegree.1, cherry_outDegree.1, ?_⟩
  · intro u h
    have : ∀ a b : Fin 3, Relation.TransGen cherryDigraph.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => rcases h with ⟨rfl, rfl | rfl⟩ <;> decide
      | tail _ h ih => rcases h with ⟨rfl, rfl | rfl⟩ <;> omega
    exact Nat.lt_irrefl _ (this u u h)
  · intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨rfl, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨rfl, Or.inr rfl⟩
  · intro v hv
    fin_cases v
    · exact (hv rfl).elim
    · exact Or.inl ⟨cherry_inDegree.2.1, Or.inl cherry_outDegree.2.1⟩
    · exact Or.inl ⟨cherry_inDegree.2.2, Or.inl cherry_outDegree.2.2⟩

private def cherryLeafLabelled : LeafLabelled 3 2 :=
  ⟨⟨cherryDigraph, 0, Fin.succ⟩, by
    refine ⟨Fin.succ_injective _, ?_⟩
    intro v
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, cherry_outDegree.1, OfNat.ofNat_ne_zero, false_iff,
        not_exists]
      intro i hi
      exact Fin.succ_ne_zero i hi
    · simp only [Fin.mk_one, Fin.isValue, cherry_outDegree.2.1, true_iff]
      exact ⟨0, rfl⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, cherry_outDegree.2.2, true_iff]
      exact ⟨1, rfl⟩⟩

/-! ### Positive tests for all 9 theorems -/

/-- Test `card_of_isNetwork` on the 3-vertex cherry (2 leaves, 0 reticulations). -/
example : Fintype.card (Fin 3) + 1 =
    2 * leafCount cherryDigraph + 2 * reticulationCount cherryDigraph :=
  card_of_isNetwork cherry_isNetwork

/-- Test `hasSum_treeChildGeneratingFunction` at `z = 1 / 2`. -/
example :
    (HasSum (fun n : ℕ =>
        (vertexLabelledTreeChildCount 1 n : ℝ) * (1 / 2 : ℝ) ^ n / n.factorial)
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 * Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
        (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ =>
        (vertexLabelledTreeChildCount 2 n : ℝ) * (1 / 2 : ℝ) ^ n / n.factorial)
      ((1 / 2 : ℝ) * ((-((1 / 2 : ℝ) ^ 2) ^ 4 + 8 * ((1 / 2 : ℝ) ^ 2) ^ 3) -
          8 * ((1 / 2 : ℝ) ^ 2) ^ 3 * Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
        (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ =>
        (vertexLabelledTreeChildCount 3 n : ℝ) * (1 / 2 : ℝ) ^ n / n.factorial)
      ((1 / 2 : ℝ) * ((-35 * ((1 / 2 : ℝ) ^ 2) ^ 6 + 175 * ((1 / 2 : ℝ) ^ 2) ^ 5) -
          (34 * ((1 / 2 : ℝ) ^ 2) ^ 6 + 175 * ((1 / 2 : ℝ) ^ 2) ^ 5) *
            Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
        (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ ((11 : ℝ) / 2)) :=
  hasSum_treeChildGeneratingFunction (1 / 2) (by norm_num)

/-- Test `hasSum_normalGeneratingFunction` at `z = 1 / 2`. -/
example :
    (HasSum (fun n : ℕ =>
        (vertexLabelledNormalCount 1 n : ℝ) * (1 / 2 : ℝ) ^ n / n.factorial)
      ((1 / 2 : ℝ) * ((2 - 3 * (1 / 2 : ℝ) ^ 2) -
          (2 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
        (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ =>
        (vertexLabelledNormalCount 2 n : ℝ) * (1 / 2 : ℝ) ^ n / n.factorial)
      ((1 / 2 : ℝ) * ((11 * ((1 / 2 : ℝ) ^ 2) ^ 4 - 66 * ((1 / 2 : ℝ) ^ 2) ^ 3 +
            50 * ((1 / 2 : ℝ) ^ 2) ^ 2 - 8 * (1 / 2 : ℝ) ^ 2) -
          (-28 * ((1 / 2 : ℝ) ^ 2) ^ 3 + 42 * ((1 / 2 : ℝ) ^ 2) ^ 2 - 8 * (1 / 2 : ℝ) ^ 2) *
            Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
        (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ =>
        (vertexLabelledNormalCount 3 n : ℝ) * (1 / 2 : ℝ) ^ n / n.factorial)
      ((1 / 2 : ℝ) * ((877 * ((1 / 2 : ℝ) ^ 2) ^ 6 - 3065 * ((1 / 2 : ℝ) ^ 2) ^ 5 +
            2392 * ((1 / 2 : ℝ) ^ 2) ^ 4 - 628 * ((1 / 2 : ℝ) ^ 2) ^ 3 +
            64 * ((1 / 2 : ℝ) ^ 2) ^ 2) -
          (110 * ((1 / 2 : ℝ) ^ 2) ^ 6 - 1455 * ((1 / 2 : ℝ) ^ 2) ^ 5 +
            1860 * ((1 / 2 : ℝ) ^ 2) ^ 4 - 564 * ((1 / 2 : ℝ) ^ 2) ^ 3 +
            64 * ((1 / 2 : ℝ) ^ 2) ^ 2) * Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
        (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ ((11 : ℝ) / 2)) :=
  hasSum_normalGeneratingFunction (1 / 2) (by norm_num)

/-- Test `vertexLabelledTreeChildCount_eq` yields concrete nonzero values. -/
example : vertexLabelledTreeChildCount 1 3 = 0 ∧
    vertexLabelledTreeChildCount 1 5 = 120 ∧
    vertexLabelledTreeChildCount 2 9 = 2540160 := by
  have h1 := (vertexLabelledTreeChildCount_eq 1 (by omega)).1
  have h2 := (vertexLabelledTreeChildCount_eq 2 (by omega)).1
  have h3 := (vertexLabelledTreeChildCount_eq 4 (by omega)).2.1
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Nat.factorial, Nat.choose] at h1; exact h1
  · norm_num [Nat.factorial, Nat.choose] at h2; exact_mod_cast h2
  · norm_num [Nat.factorial, Nat.choose] at h3; exact_mod_cast h3

/-- Test `vertexLabelledTreeChildCount_eq` for `k = 3` at `n = 6` (nonzero). -/
example : vertexLabelledTreeChildCount 3 13 = 660064204800 := by
  have h := (vertexLabelledTreeChildCount_eq 6 (by omega)).2.2 (by omega)
  norm_num [Nat.factorial, Nat.choose] at h; exact_mod_cast h

/-- Test `vertexLabelledNormalCount_eq` yields concrete values. -/
example : vertexLabelledNormalCount 1 5 = 0 ∧
    vertexLabelledNormalCount 1 7 = 2520 ∧
    vertexLabelledNormalCount 2 9 = 0 := by
  have h1 := (vertexLabelledNormalCount_eq 2 (by omega)).1
  have h2 := (vertexLabelledNormalCount_eq 3 (by omega)).1
  have h3 := (vertexLabelledNormalCount_eq 4 (by omega)).2.1
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Nat.factorial, Nat.choose] at h1; exact h1
  · norm_num [Nat.factorial, Nat.choose] at h2; exact_mod_cast h2
  · norm_num [Nat.factorial, Nat.choose] at h3; exact h3

/-- Test `leafLabelledCount_eq` at `k = 1, ℓ = 3`. -/
example :
    (leafLabelledTreeChildCount 1 3 : ℚ) =
      ((3 : ℕ).factorial : ℚ) / ((7 : ℕ).factorial : ℚ) *
        (vertexLabelledTreeChildCount 1 7 : ℚ) ∧
    (leafLabelledNormalCount 1 3 : ℚ) =
      ((3 : ℕ).factorial : ℚ) / ((7 : ℕ).factorial : ℚ) *
        (vertexLabelledNormalCount 1 7 : ℚ) :=
  leafLabelledCount_eq 1 3

/-- Test `leafLabelledTreeChildCount_one` at `ℓ = 2` and `ℓ = 3`. -/
example : leafLabelledTreeChildCount 1 2 = 2 ∧ leafLabelledTreeChildCount 1 3 = 21 := by
  have h2 := (leafLabelledTreeChildCount_one 2 (by omega)).1
  have h3 := (leafLabelledTreeChildCount_one 3 (by omega)).2
  refine ⟨?_, h3⟩
  norm_num [Nat.factorial, Nat.choose] at h2; exact_mod_cast h2

/-- Test `relabellings_mul_labelSymmetries` on the 3-vertex cherry. -/
example : relabellings cherryLeafLabelled * labelSymmetries cherryLeafLabelled = 2 ∧
    ∃ f : ℕ, labelSymmetries cherryLeafLabelled = 2 ^ f :=
  relabellings_mul_labelSymmetries cherryLeafLabelled cherry_isNetwork

/-- Test `exists_card_div_factorial_eq` on the class of all 3-vertex networks with 2 leaves. -/
example :
    haveI : Finite (Digraph (Fin 3)) :=
      Finite.of_injective (fun G : Digraph (Fin 3) => G.Adj) fun G₁ G₂ h => by
        cases G₁; cases G₂; congr
    haveI : Finite (LeafLabelled 3 2) := Subtype.finite
    let C : Finset (LeafLabelled 3 2) :=
      (Set.toFinite {p : LeafLabelled 3 2 | IsNetwork p.val.1 p.val.2.1}).toFinset
    ∃ (a j : ℕ),
      (Nat.card (Quot fun x y : {p : LeafLabelled 3 2 // p ∈ C} =>
          LeafLabelledIso x.val y.val) : ℚ) / ((2 : ℕ).factorial : ℚ) = (a : ℚ) / 2 ^ j := by
  have : Finite (Digraph (Fin 3)) :=
    Finite.of_injective (fun G : Digraph (Fin 3) => G.Adj) fun G₁ G₂ h => by
      cases G₁; cases G₂; congr
  have : Finite (LeafLabelled 3 2) := Subtype.finite
  intro C
  refine exists_card_div_factorial_eq C ?_ ?_ ?_
  · intro p hp
    exact (Set.Finite.mem_toFinset _).mp hp
  · intro p hp q hq
    refine (Set.Finite.mem_toFinset _).mpr ?_
    obtain ⟨e, hr, _, he⟩ := hq
    have hpnet : IsNetwork p.val.1 p.val.2.1 := (Set.Finite.mem_toFinset _).mp hp
    have hin : ∀ v : Fin 3, inDegree q.val.1 v = inDegree p.val.1 (e.symm v) := fun v => by
      unfold inDegree
      exact Nat.card_congr
        { toFun := fun u => ⟨e.symm u.1, (he (e.symm u.1) (e.symm v)).mpr (by simpa using u.2)⟩
          invFun := fun u => ⟨e u.1, by simpa using (he u.1 (e.symm v)).mp u.2⟩
          left_inv := fun u => Subtype.ext (e.apply_symm_apply u.1)
          right_inv := fun u => Subtype.ext (e.symm_apply_apply u.1) }
    have hout : ∀ v : Fin 3, outDegree q.val.1 v = outDegree p.val.1 (e.symm v) := fun v => by
      unfold outDegree
      refine Set.ncard_congr (fun u _ => e.symm u) ?_ ?_ ?_
      · intro u hu
        exact (he (e.symm v) (e.symm u)).mpr (by simpa using hu)
      · intro u₁ u₂ _ _ h; exact e.symm.injective h
      · intro u hu
        exact ⟨e u, by simpa using (he (e.symm v) u).mp hu, e.symm_apply_apply u⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u huv
      have hgen : ∀ a b, Relation.TransGen q.val.1.Adj a b →
          Relation.TransGen p.val.1.Adj (e.symm a) (e.symm b) := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single ((he _ _).mpr (by simpa using h))
        | tail _ h ih => exact ih.tail ((he _ _).mpr (by simpa using h))
      exact hpnet.1 (e.symm u) (hgen u u huv)
    · intro v
      have hgen : ∀ w, Relation.ReflTransGen p.val.1.Adj p.val.2.1 w →
          Relation.ReflTransGen q.val.1.Adj (e p.val.2.1) (e w) := by
        intro w hw
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h ih => exact ih.tail ((he _ _).mp h)
      simpa [hr] using hgen (e.symm v) (hpnet.2.1 (e.symm v))
    · rw [hin, ← hr, e.symm_apply_apply]; exact hpnet.2.2.1
    · rw [hout, ← hr, e.symm_apply_apply]; exact hpnet.2.2.2.1
    · intro v hv
      have hv' : e.symm v ≠ p.val.2.1 := fun h => hv (by rw [← hr, ← h, e.apply_symm_apply])
      rw [hin, hout]; exact hpnet.2.2.2.2 (e.symm v) hv'
  · intro p hp _ q hq1 hq2 _
    refine (Set.Finite.mem_toFinset _).mpr ?_
    have hpnet : IsNetwork p.val.1 p.val.2.1 := (Set.Finite.mem_toFinset _).mp hp
    change IsNetwork q.val.1 q.val.2.1
    rw [hq1, hq2]
    exact hpnet

/-! ### Negative boundary tests -/

/-- Boundary check: `2 ≤ n` in `vertexLabelledTreeChildCount_eq` for `k = 3` cannot be dropped;
at `n = 1` the RHS evaluates to `-51 / 8 < 0`, which cannot equal any natural-number count. -/
example :
    (vertexLabelledTreeChildCount 3 (2 * 1 + 1) : ℚ) ≠
      (2 * 1 + 1).factorial *
        ((2 : ℚ) ^ (-(1 : ℤ)) * (2 * 1).choose 1 *
            ((1 ^ 2 * (1 - 1) * (1 - 2) * (1 - 3) * (1 - 4)) / (3 * (2 * 1 - 1))) -
          2 ^ 1 * ((1 / 192) * (1 - 2) * (1 - 3) * (1 - 4) * (48 * 1 - 65))) := by
  have hneg :
      ((2 * 1 + 1).factorial : ℚ) *
        ((2 : ℚ) ^ (-(1 : ℤ)) * (2 * 1).choose 1 *
            ((1 ^ 2 * (1 - 1) * (1 - 2) * (1 - 3) * (1 - 4)) / (3 * (2 * 1 - 1))) -
          2 ^ 1 * ((1 / 192) * (1 - 2) * (1 - 3) * (1 - 4) * (48 * 1 - 65))) < 0 := by
    norm_num [Nat.factorial, Nat.choose]
  exact ne_of_gt (lt_of_lt_of_le hneg (Nat.cast_nonneg _))

/-- Boundary check: `2 ≤ n` in `vertexLabelledNormalCount_eq` for `k = 3` cannot be dropped;
at `n = 1` the RHS evaluates to `-165 / 8 < 0`, which cannot equal any natural-number count. -/
example :
    (vertexLabelledNormalCount 3 (2 * 1 + 1) : ℚ) ≠
      (2 * 1 + 1).factorial *
        ((2 : ℚ) ^ (-(1 : ℤ)) * (2 * 1).choose 1 *
            ((1 * (1 - 1) * (1 ^ 4 + 15 * 1 ^ 3 - 158 * 1 ^ 2 + 324 * 1 + 40)) /
              (3 * (2 * 1 - 1))) -
          2 ^ 1 * ((1 / 192) *
            (144 * 1 ^ 4 - 751 * 1 ^ 3 - 1089 * 1 ^ 2 + 9106 * 1 - 7080))) := by
  have hneg :
      ((2 * 1 + 1).factorial : ℚ) *
        ((2 : ℚ) ^ (-(1 : ℤ)) * (2 * 1).choose 1 *
            ((1 * (1 - 1) * (1 ^ 4 + 15 * 1 ^ 3 - 158 * 1 ^ 2 + 324 * 1 + 40)) /
              (3 * (2 * 1 - 1))) -
          2 ^ 1 * ((1 / 192) *
            (144 * 1 ^ 4 - 751 * 1 ^ 3 - 1089 * 1 ^ 2 + 9106 * 1 - 7080))) < 0 := by
    norm_num [Nat.factorial, Nat.choose]
  exact ne_of_gt (lt_of_lt_of_le hneg (Nat.cast_nonneg _))

/-- Boundary check: `IsNetwork` in `relabellings_mul_labelSymmetries` cannot be dropped;
a 3-leaf star (root of out-degree 3) has `labelSymmetries = 6`, not a power of 2. -/
private def star3Digraph : Digraph (Fin 4) where
  Adj u v := u = 0 ∧ v ≠ 0

private lemma star3_outDegree :
    outDegree star3Digraph 0 = 3 ∧
    outDegree star3Digraph 1 = 0 ∧
    outDegree star3Digraph 2 = 0 ∧
    outDegree star3Digraph 3 = 0 := by
  classical
  have h0 : outDegree star3Digraph 0 = 3 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood star3Digraph 0 =
        ({1, 2, 3} : Finset (Fin 4)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, star3Digraph]
    rw [this, Set.ncard_coe_finset]; rfl
  have h1 : outDegree star3Digraph 1 = 0 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood star3Digraph 1 =
        (∅ : Finset (Fin 4)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, star3Digraph]
    rw [this, Set.ncard_coe_finset]; rfl
  have h2 : outDegree star3Digraph 2 = 0 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood star3Digraph 2 =
        (∅ : Finset (Fin 4)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, star3Digraph]
    rw [this, Set.ncard_coe_finset]; rfl
  have h3 : outDegree star3Digraph 3 = 0 := by
    unfold outDegree
    have : Digraph.SecondNeighborhood.outNeighborhood star3Digraph 3 =
        (∅ : Finset (Fin 4)) := by
      ext u; fin_cases u <;> simp [Digraph.SecondNeighborhood.outNeighborhood, star3Digraph]
    rw [this, Set.ncard_coe_finset]; rfl
  exact ⟨h0, h1, h2, h3⟩

private def star3LeafLabelled : LeafLabelled 4 3 :=
  ⟨⟨star3Digraph, 0, Fin.succ⟩, by
    refine ⟨Fin.succ_injective _, ?_⟩
    intro v
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, star3_outDegree.1, OfNat.ofNat_ne_zero, false_iff,
        not_exists]
      intro i hi
      exact Fin.succ_ne_zero i hi
    · simp only [Fin.mk_one, Fin.isValue, star3_outDegree.2.1, true_iff]; exact ⟨0, rfl⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, star3_outDegree.2.2.1, true_iff]; exact ⟨1, rfl⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, star3_outDegree.2.2.2, true_iff]; exact ⟨2, rfl⟩⟩

example : ¬ ∃ f : ℕ, labelSymmetries star3LeafLabelled = 2 ^ f := by
  have h6 : labelSymmetries star3LeafLabelled = 6 := by
    have hall : ∀ π : Equiv.Perm (Fin 3),
        ∃ e : Fin 4 ≃ Fin 4,
          e star3LeafLabelled.val.2.1 = star3LeafLabelled.val.2.1 ∧
          (∀ i, e (star3LeafLabelled.val.2.2 (π i)) = star3LeafLabelled.val.2.2 i) ∧
          ∀ u v, star3LeafLabelled.val.1.Adj u v ↔
            star3LeafLabelled.val.1.Adj (e u) (e v) := by
      intro π
      let e : Fin 4 ≃ Fin 4 :=
        (finSuccEquiv 3).trans ((Equiv.optionCongr π.symm).trans (finSuccEquiv 3).symm)
      refine ⟨e, ?_, ?_, ?_⟩
      · simp [e, star3LeafLabelled, -Equiv.optionCongr_symm]
      · intro i
        simp [e, star3LeafLabelled, -Equiv.optionCongr_symm]
      · intro u v
        have he0 : ∀ x : Fin 4, e x = 0 ↔ x = 0 := fun x => by
          constructor
          · intro hx
            have := congrArg e.symm hx
            simpa [e, -Equiv.optionCongr_symm] using this
          · rintro rfl; simp [e, -Equiv.optionCongr_symm]
        simp only [star3LeafLabelled, star3Digraph, ne_eq, he0]
    unfold labelSymmetries
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    decide
  rw [h6]
  rintro ⟨f, hf⟩
  have hle : f ≤ 3 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases f <;> omega

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsComplete

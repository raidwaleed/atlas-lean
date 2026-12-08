/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ConnectomeLaplacianComplete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.ConnectomeLaplacianComplete` -/

open Matrix Connectome

namespace DomainsTest.Biology.ConnectomeLaplacianComplete

/-- Nonzero positive test for `normalizedLaplacian_spectrum`: on the connected bipartite graph
`K₂` (`W = !![0, 1; 1, 0]`), the normalized Laplacian has 1-dimensional kernel spanned by
`‖scaled W 1‖⁻¹ • scaled W 1`, strictly positive second-smallest eigenvalue (`λ₀ > 0`), and
largest eigenvalue equal to `2` (witnessed by bipartition `A = {0}`, `B = {1}`). -/
example :
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hW : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker = 1 ∧
      0 < (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
          finrank_euclideanSpace ⟨0, by decide⟩ ∧
      (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
          finrank_euclideanSpace ⟨0, by decide⟩ = 2 := by
  intro W hW
  have hw : ∀ u v, 0 ≤ W u v := fun u v => by fin_cases u <;> fin_cases v <;> norm_num [W]
  have hdiag : ∀ i, W i i = 0 := fun i => by fin_cases i <;> norm_num [W]
  have hd : ∀ v, 0 < WeightedGraphSignal.degree W v := fun v => by
    fin_cases v <;> norm_num [WeightedGraphSignal.degree, Fin.sum_univ_two, W]
  have hmain := normalizedLaplacian_spectrum W hW hw hdiag hd (by decide)
  have h01 : (posWeightGraph W).Adj 0 1 := by
    rw [posWeightGraph, EndpointMapMultigraph.underlyingGraph_adj]
    exact ⟨by decide, ⟨(0, 1), by norm_num [W]⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hconn : (posWeightGraph W).Connected := by
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact .refl _
  have hcomp1 : Nat.card (posWeightGraph W).ConnectedComponent = 1 := by
    have : Subsingleton (posWeightGraph W).ConnectedComponent :=
      ⟨fun c₁ c₂ => by
        rw [← c₁.out_eq, ← c₂.out_eq]
        exact SimpleGraph.ConnectedComponent.sound (hconn c₁.out c₂.out)⟩
    exact Nat.card_unique
  have hbip : ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c := by
    refine ⟨(posWeightGraph W).connectedComponentMk 0, {0}, {1}, ⟨0, rfl⟩, ⟨1, rfl⟩,
      by simp, ?_, ?_⟩
    · intro v
      fin_cases v
      · simp
      · simp [SimpleGraph.ConnectedComponent.sound h01.symm.reachable]
    · intro u v huv
      fin_cases u <;> fin_cases v
      · norm_num [W] at huv
      · simp
      · simp
      · norm_num [W] at huv
  refine ⟨hmain.1.trans hcomp1, hmain.2.1.mpr hconn, hmain.2.2.2.mpr hbip⟩

/-- Genuine negative boundary test (dropping `hw : ∀ u v, 0 ≤ W u v`): on `Fin 3` with symmetric
zero-diagonal signed weights `W = !![0, 2, -1; 2, 0, 2; -1, 2, 0]`, every degree is positive
(`d = ![1, 4, 1]`), `2 ≤ 3`, and `posWeightGraph W` is connected (path `0 — 1 — 2`), yet
`x = ![1, 0, -1]` lies in `ker (normalized W)` without being a scalar multiple of
`‖scaled W 1‖⁻¹ • scaled W 1`, so the kernel-span conclusion fails. -/
example :
    let W : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, -1; 2, 0, 2; -1, 2, 0]
    W.IsSymm ∧ (∀ i, W i i = 0) ∧ (∀ v, 0 < WeightedGraphSignal.degree W v) ∧
      (posWeightGraph W).Connected ∧
      (WeightedGraphSignal.normalized W) *ᵥ (![1, 0, -1] : Fin 3 → ℝ) = 0 ∧
      ¬ ∃ c : ℝ, (![1, 0, -1] : Fin 3 → ℝ) =
        c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ • ⇑(WeightedGraphSignal.scaled W 1)) := by
  intro W
  have hW : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ i, W i i = 0 := fun i => by fin_cases i <;> norm_num [W]
  have hd0 : WeightedGraphSignal.degree W 0 = 1 := by
    norm_num [WeightedGraphSignal.degree, Fin.sum_univ_three, W]
  have hd1 : WeightedGraphSignal.degree W 1 = 4 := by
    norm_num [WeightedGraphSignal.degree, Fin.sum_univ_three, W]
  have hd2 : WeightedGraphSignal.degree W 2 = 1 := by
    norm_num [WeightedGraphSignal.degree, Fin.sum_univ_three, W]
  have hd : ∀ v, 0 < WeightedGraphSignal.degree W v := fun v => by
    fin_cases v <;> norm_num [hd0, hd1, hd2]
  have h01 : (posWeightGraph W).Adj 0 1 := by
    rw [posWeightGraph, EndpointMapMultigraph.underlyingGraph_adj]
    exact ⟨by decide, ⟨(0, 1), by norm_num [W]⟩, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : (posWeightGraph W).Adj 1 2 := by
    rw [posWeightGraph, EndpointMapMultigraph.underlyingGraph_adj]
    exact ⟨by decide, ⟨(1, 2), by norm_num [W]⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hconn : (posWeightGraph W).Connected := by
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .refl _
  have hker : (WeightedGraphSignal.normalized W) *ᵥ (![1, 0, -1] : Fin 3 → ℝ) = 0 := by
    ext i
    simp only [WeightedGraphSignal.normalized, WeightedGraphSignal.laplacian,
      WeightedGraphSignal.invSqrtDegree, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Pi.zero_apply]
    fin_cases i <;> norm_num [hd0, hd1, hd2, W]
  have hnot : ¬ ∃ c : ℝ, (![1, 0, -1] : Fin 3 → ℝ) =
      c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ • ⇑(WeightedGraphSignal.scaled W 1)) := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, WeightedGraphSignal.scaled, Pi.one_apply, mul_one,
      hd0, hd1, Real.sqrt_one] at h0 h1
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc0 : c * ‖WeightedGraphSignal.scaled W 1‖⁻¹ = 0 := by linarith
    linarith
  exact ⟨hW, hdiag, hd, hconn, hker, hnot⟩

end DomainsTest.Biology.ConnectomeLaplacianComplete

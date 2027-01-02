/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ConnectomeNetworkDiffusion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of the eigenmode relaxation of the connectome network diffusion model

Two regions joined by a connection of weight `1`. The normalized Laplacian `L` is
`[[1, -1], [-1, 1]]`, with the eigenvalues `0` and `2` and the orthonormal eigenvectors
`u₀ = (1, 1) / √2` and `u₁ = (1, -1) / √2`.

* For `β = 1` and `x₀ = (1, 0)`, every solution on `[0, ∞)` of `x' = -L x` with `x(0) = x₀` equals
  `(1 / √2) u₀ + exp (-2 t) (1 / √2) u₁` at every `t ≥ 0`.
-/

public section

open scoped RealInnerProductSpace
open Matrix
open WantedExt.Biology.Neuroscience.ConnectomeNetworkDiffusionWanted

namespace DomainsTest.Biology.Neuroscience.ConnectomeNetworkDiffusion

/-- One connection of weight `1` between two regions. -/
private def W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma degree_W (i : Fin 2) : WeightedGraphSignal.degree W i = 1 := by
  fin_cases i <;> simp [WeightedGraphSignal.degree, W, Fin.sum_univ_two]

private lemma normalized_W : WeightedGraphSignal.normalized W = !![1, -1; -1, 1] := by
  rw [WeightedGraphSignal.normalized_eq_sub W fun v => by rw [degree_W]; exact one_pos]
  have h1 : WeightedGraphSignal.invSqrtDegree W = 1 := by
    rw [WeightedGraphSignal.invSqrtDegree]
    simp only [degree_W, Real.sqrt_one, inv_one, diagonal_one]
  rw [h1, one_mul, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W]

private lemma connected_W : (Connectome.posWeightGraph W).Connected := by
  have h01 : (Connectome.posWeightGraph W).Adj 0 1 := by
    rw [Connectome.posWeightGraph, EndpointMapMultigraph.underlyingGraph]
    simp [W]
  refine (SimpleGraph.connected_iff _).2 ⟨fun i j => ?_, ⟨0⟩⟩
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- The two eigenvectors. -/
private noncomputable def v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / √2, 1 / √2], WithLp.toLp 2 ![1 / √2, -(1 / √2)]]

private lemma orthonormal_v : Orthonormal ℝ v := by
  have h2 : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [v, PiLp.inner_apply, Fin.sum_univ_two] <;> simp <;> linarith

/-- The eigenbasis. -/
private noncomputable def u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (basisOfOrthonormalOfCardEqFinrank orthonormal_v (by simp)).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]
    exact orthonormal_v)

private lemma u_apply (k : Fin 2) : u k = v k := by
  rw [u, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma mode_u (k : Fin 2) : (WeightedGraphSignal.normalized W).toEuclideanLin (u k) =
    (![0, 2] : Fin 2 → ℝ) k • u k := by
  rw [normalized_W, u_apply]
  refine PiLp.ext fun i => ?_
  change (!![1, -1; -1, 1] *ᵥ (v k).ofLp) i = (![0, 2] : Fin 2 → ℝ) k * (v k).ofLp i
  fin_cases k <;> fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma monotone_eigenvalue : Monotone (![0, 2] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact zero_le_two
  · exact absurd hij (by decide)
  · exact le_rfl

example (y : ℝ → EuclideanSpace ℝ (Fin 2)) (h0 : y 0 = WithLp.toLp 2 ![1, 0])
    (hy : IsIntegralCurveOn y
      (fun _ x => (-1 : ℝ) • (WeightedGraphSignal.normalized W).toEuclideanLin x) (Set.Ici 0))
    (t : ℝ) (ht : 0 ≤ t) :
    y t = (1 / √2) • u 0 + (Real.exp (-2 * t) * (1 / √2)) • u 1 := by
  obtain ⟨-, -, -, -, huniq, hexp⟩ := connectome_network_diffusion W
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [W])
    (fun i => by fin_cases i <;> rfl) (fun i => by rw [degree_W]; exact one_pos) (by simp)
    connected_W 1 one_pos u ![0, 2] monotone_eigenvalue mode_u
    (WithLp.toLp 2 ![1, 0])
  have h1 := huniq y h0 hy ht
  have h2 := hexp t ht
  have hz : (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))) = (0 : Fin 2) := rfl
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [h1]
  refine h2.trans ?_
  have i0 : ⟪u 0, WithLp.toLp 2 ![1, 0]⟫ = 1 / √2 := by
    rw [u_apply]
    simp [v, PiLp.inner_apply, Fin.sum_univ_two]
  have i1 : ⟪u 1, WithLp.toLp 2 ![1, 0]⟫ = 1 / √2 := by
    rw [u_apply]
    simp [v, PiLp.inner_apply, Fin.sum_univ_two]
  change ⟪u 0, WithLp.toLp 2 ![1, 0]⟫ • u 0 + ∑ k ∈ Finset.univ.erase (0 : Fin 2),
    (Real.exp (-1 * t * (![0, 2] : Fin 2 → ℝ) k) * ⟪u k, WithLp.toLp 2 ![1, 0]⟫) • u k = _
  rw [he, Finset.sum_singleton, i0, i1]
  congr 3
  simp
  ring

end DomainsTest.Biology.Neuroscience.ConnectomeNetworkDiffusion

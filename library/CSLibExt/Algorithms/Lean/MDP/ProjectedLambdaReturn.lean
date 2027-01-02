/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LambdaReturnOperator
public import MathlibExt.Probability.MarkovChain.StationaryNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CSLibExt.Algorithms.Lean.MDP.LinearModelFixedPoint

/-!
# Contraction of the projected λ-return

Temporal-difference learning with linear function approximation looks for a value function in the
span of the columns of a feature matrix $\Phi$. Assume that its columns are linearly independent,
$P$ is a finite stochastic matrix with a strictly positive stationary vector $\pi$, and
$0 \le \gamma < 1$, $0 \le \lambda \le 1$. We study the λ-return followed by the projection
$\Pi = \Phi (\Phi^\top D \Phi)^{-1} \Phi^\top D$, where $D = \operatorname{diag}(\pi)$. The
projection sends every value function to its nearest point in the span in the stationary norm
$\lVert v \rVert_D = (\sum_i \pi_i v_i^2)^{1/2}$, and the λ-return contracts that norm by
$\beta = \gamma(1 - \lambda)/(1 - \gamma\lambda) < 1$, without reversibility.

* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.weightedProjection`: the projection $\Pi$.
* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.projected_lambdaReturn_contraction`: the Gram
  matrix is invertible, $\Pi$ is the nearest-point map onto the span, and, with $T = T^{(\lambda)}$,
  $\lVert \Pi T J - \Pi T K \rVert_D \le \lVert T J - T K \rVert_D \le \beta \lVert J - K \rVert_D$.

The λ-return operator and its resolvent come from
`CSLibExt.Algorithms.Lean.MDP.LambdaReturnOperator`, and the nonexpansiveness of $P$ in the
stationary norm from `MathlibExt.Probability.MarkovChain.StationaryNorm`.
-/

@[expose] public section

open Finset Matrix MathlibExt.Probability.AbsoluteSpectralGap

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- **Weighted projection: for finite sets $S$ and $\iota$, a real $S \times \iota$ matrix $\Phi$
and a real vector $\pi$ on $S$, with $D = \operatorname{diag}(\pi)$, the weighted projection is
the $S \times S$ matrix $\Pi = \Phi (\Phi^\top D \Phi)^{-1} \Phi^\top D$.** Here the inverse of a
matrix that is not invertible is $0$. For positive weights and independent columns, $\Pi$ gives
the nearest point in the column span in the weighted norm. For dependent columns it may not.

Source: introduced here, as notation. -/
noncomputable def weightedProjection (Φ : Matrix S ι ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  Φ * (Φᵀ * diagonal π * Φ)⁻¹ * Φᵀ * diagonal π

omit [DecidableEq ι] in
-- The weighted pairing with a vector of the span of the features.
private theorem weightedPairing_mulVec (π a : S → ℝ) (Φ : Matrix S ι ℝ) (x : ι → ℝ) :
    weightedPairing π a (Φ *ᵥ x) = x ⬝ᵥ ((Φᵀ * diagonal π) *ᵥ a) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [weightedPairing_eq_sum, dotProduct, mulVec_diagonal]

-- The Gram matrix is invertible for positive weights and independent columns.
private theorem isUnit_gram {π : S → ℝ} (hπ : ∀ s, 0 < π s) {Φ : Matrix S ι ℝ}
    (hΦ : ∀ u, Φ *ᵥ u = 0 → u = 0) : IsUnit (Φᵀ * diagonal π * Φ) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (Φᵀ * diagonal π) *ᵥ (Φ *ᵥ (x - y)) = 0 := by
    rw [mulVec_mulVec, mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.1 (hΦ _ (mulVec_eq_zero_of_gram hπ h0))

-- The residual of the projection is orthogonal to the features.
private theorem mulVec_sub_weightedProjection {π : S → ℝ} (hπ : ∀ s, 0 < π s)
    {Φ : Matrix S ι ℝ} (hΦ : ∀ u, Φ *ᵥ u = 0 → u = 0) (v : S → ℝ) :
    (Φᵀ * diagonal π) *ᵥ (v - weightedProjection Φ π *ᵥ v) = 0 := by
  have hdet := (isUnit_iff_isUnit_det _).1 (isUnit_gram hπ hΦ)
  have h : Φᵀ * diagonal π * weightedProjection Φ π = Φᵀ * diagonal π := by
    rw [weightedProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [mulVec_sub, mulVec_mulVec, h, sub_self]

-- The projection lies in the span of the features.
private theorem weightedProjection_mulVec_eq (Φ : Matrix S ι ℝ) (π v : S → ℝ) :
    weightedProjection Φ π *ᵥ v = Φ *ᵥ ((Φᵀ * diagonal π * Φ)⁻¹ *ᵥ ((Φᵀ * diagonal π) *ᵥ v)) := by
  rw [weightedProjection, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

omit [DecidableEq ι] in
-- Pythagoras: a vector orthogonal to the features and a vector in their span.
private theorem weightedPairing_add_mulVec {π : S → ℝ} {Φ : Matrix S ι ℝ} {a : S → ℝ}
    (ha : (Φᵀ * diagonal π) *ᵥ a = 0) (x : ι → ℝ) :
    weightedPairing π (a + Φ *ᵥ x) (a + Φ *ᵥ x) =
      weightedPairing π a a + weightedPairing π (Φ *ᵥ x) (Φ *ᵥ x) := by
  have hcross : weightedPairing π a (Φ *ᵥ x) = 0 := by
    rw [weightedPairing_mulVec, ha, dotProduct_zero]
  have hexp : ∀ b c : S → ℝ, weightedPairing π (b + c) (b + c) =
      weightedPairing π b b + weightedPairing π c c + 2 * weightedPairing π b c := by
    intro b c
    simp only [weightedPairing_eq_sum, Pi.add_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hcross]
  ring

-- The difference of two λ-returns: `T J - T K = γ (1 - λ) R P (J - K)`, with `R` the resolvent.
private theorem lambdaReturnOperator_sub_lambdaReturnOperator {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (g : S → S → ℝ) (J K : S → ℝ) :
    lambdaReturnOperator P hP hγ0 hγ1 lam g J - lambdaReturnOperator P hP hγ0 hγ1 lam g K =
      (γ * (1 - lam)) • ((1 - (γ * lam) • P)⁻¹ *ᵥ (P *ᵥ (J - K))) := by
  have hspec := (lambdaReturnOperator_spec hP hγ0 hγ1 g (c := fun i ↦ ∑ j, P i j * g i j)
    fun _ ↦ rfl).2.2.1 lam hl0 hl1
  have hdet := (isUnit_iff_isUnit_det _).1 hspec.1
  have hJ := hspec.2 J
  have hK := hspec.2 K
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - (γ * lam) • P)⁻¹ := ⟨_, rfl⟩
  rw [← hR] at hJ hK ⊢
  have hRx : R *ᵥ ((1 - (γ * lam) • P) *ᵥ (J - K)) = J - K := by
    rw [mulVec_mulVec, hR, nonsing_inv_mul _ hdet, one_mulVec]
  simp only [sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_add, mulVec_smul] at hJ hK hRx
  rw [mulVec_sub, mulVec_sub]
  linear_combination (norm := module) hJ - hK - hRx

-- The resolvent applied after `P` is bounded in the stationary norm: `(1 - γλ) ‖R P x‖ ≤ ‖x‖`.
private theorem sqrt_weightedPairing_inv_mulVec_le {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ} (hπ0 : ∀ s, 0 ≤ π s) (hπP : π ᵥ* P = π) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (x : S → ℝ) :
    (1 - q) * √(weightedPairing π ((1 - q • P)⁻¹ *ᵥ (P *ᵥ x)) ((1 - q • P)⁻¹ *ᵥ (P *ᵥ x))) ≤
      √(weightedPairing π x x) := by
  have hdet : IsUnit (1 - q • P).det := (isUnit_iff_isUnit_det _).1
    (isUnit_one_sub_smul_of_mem_rowStochastic hP (abs_lt.2 ⟨by linarith, hq1⟩))
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - q • P)⁻¹ *ᵥ (P *ᵥ x) := ⟨_, rfl⟩
  rw [← hy]
  have hfix : y = P *ᵥ x + q • (P *ᵥ y) := by
    have h : (1 - q • P) *ᵥ y = P *ᵥ x := by
      rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_iff_eq_add] at h
    exact h
  have hP1 : ∀ v : S → ℝ, √(weightedPairing π (P *ᵥ v) (P *ᵥ v)) ≤ √(weightedPairing π v v) :=
    fun v ↦ by simpa using sqrt_weightedPairing_pow_mulVec_le hπ0 hP hπP 1 v
  have h1 : √(weightedPairing π y y) ≤ √(weightedPairing π x x) + q * √(weightedPairing π y y) := by
    calc √(weightedPairing π y y)
        = √(weightedPairing π (P *ᵥ x + q • (P *ᵥ y)) (P *ᵥ x + q • (P *ᵥ y))) := by
          rw [← hfix]
      _ ≤ √(weightedPairing π (P *ᵥ x) (P *ᵥ x)) +
          √(weightedPairing π (q • (P *ᵥ y)) (q • (P *ᵥ y))) :=
          sqrt_weightedPairing_add_le hπ0 _ _
      _ ≤ √(weightedPairing π x x) + q * √(weightedPairing π y y) := by
          rw [sqrt_weightedPairing_smul hπ0, abs_of_nonneg hq0]
          exact add_le_add (hP1 x) (mul_le_mul_of_nonneg_left (hP1 y) hq0)
  linarith

/-- **Contraction of the projected λ-return. Let $S$ and $\iota$ be finite sets, $P$ a stochastic
matrix on $S$, $\pi$ a vector on $S$ with positive entries and $\pi P = \pi$,
$D = \operatorname{diag}(\pi)$, $\lVert v \rVert_D = (\sum_i \pi_i v_i^2)^{1/2}$, and $\Phi$ a real
$S \times \iota$ matrix with linearly independent columns. Let $0 \le \gamma < 1$ be a discount,
$0 \le \lambda \le 1$, $g : S \times S \to \mathbb R$ a transition reward, $T = T^{(\lambda)}$ the
λ-return operator, $\Pi = \Phi (\Phi^\top D \Phi)^{-1} \Phi^\top D$ the weighted projection and
$\beta = \gamma(1 - \lambda)/(1 - \gamma\lambda)$. Then:**
1. **the Gram matrix $\Phi^\top D \Phi$ is invertible;**
2. **for every $v$, $\Pi v$ lies in the column span of $\Phi$ and is the unique point of that
   span nearest to $v$ in $\lVert \cdot \rVert_D$;**
3. **if $\iota$ is empty, then $\Pi = 0$;**
4. **$\beta < 1$;**
5. **for all $J, K : S \to \mathbb R$,
   $\lVert \Pi TJ - \Pi TK \rVert_D \le \lVert TJ - TK \rVert_D \le \beta \lVert J - K \rVert_D$;**
6. **if $\gamma = 0$ or $\lambda = 1$, then $\Pi T$ is constant.**

The matrix $\Phi$ is $\Phi(i, k) = \phi_k(i)$, so $\Phi u$ is the value function
$i \mapsto \sum_k u_k \phi_k(i)$; its columns are linearly independent when $\Phi u = 0$ only for
$u = 0$. The stationary vector need not sum to $1$.

Source: derived here. -/
theorem projected_lambdaReturn_contraction {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ : ∀ s, 0 < π s) (hπP : π ᵥ* P = π) {Φ : Matrix S ι ℝ}
    (hΦ : ∀ u, Φ *ᵥ u = 0 → u = 0) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (g : S → S → ℝ) :
    IsUnit (Φᵀ * diagonal π * Φ) ∧
    (∀ v : S → ℝ, (∃ u, weightedProjection Φ π *ᵥ v = Φ *ᵥ u) ∧ ∀ u : ι → ℝ,
      √(weightedPairing π (v - weightedProjection Φ π *ᵥ v) (v - weightedProjection Φ π *ᵥ v)) ≤
        √(weightedPairing π (v - Φ *ᵥ u) (v - Φ *ᵥ u)) ∧
      (√(weightedPairing π (v - Φ *ᵥ u) (v - Φ *ᵥ u)) =
        √(weightedPairing π (v - weightedProjection Φ π *ᵥ v)
          (v - weightedProjection Φ π *ᵥ v)) → Φ *ᵥ u = weightedProjection Φ π *ᵥ v)) ∧
    (IsEmpty ι → weightedProjection Φ π = 0) ∧
    γ * (1 - lam) / (1 - γ * lam) < 1 ∧
    (∀ J K : S → ℝ,
      √(weightedPairing π
        (weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g J -
          weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g K)
        (weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g J -
          weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g K)) ≤
        √(weightedPairing π
          (lambdaReturnOperator P hP hγ0 hγ1 lam g J - lambdaReturnOperator P hP hγ0 hγ1 lam g K)
          (lambdaReturnOperator P hP hγ0 hγ1 lam g J -
            lambdaReturnOperator P hP hγ0 hγ1 lam g K)) ∧
      √(weightedPairing π
          (lambdaReturnOperator P hP hγ0 hγ1 lam g J - lambdaReturnOperator P hP hγ0 hγ1 lam g K)
          (lambdaReturnOperator P hP hγ0 hγ1 lam g J -
            lambdaReturnOperator P hP hγ0 hγ1 lam g K)) ≤
        γ * (1 - lam) / (1 - γ * lam) * √(weightedPairing π (J - K) (J - K))) ∧
    (γ = 0 ∨ lam = 1 → ∀ J K : S → ℝ,
      weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g J =
        weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g K) := by
  have hπ0 : ∀ s, 0 ≤ π s := fun s ↦ (hπ s).le
  have hq0 : 0 ≤ γ * lam := mul_nonneg hγ0 hl0
  have hq1 : γ * lam < 1 := by nlinarith
  -- the projection: `Π v = Φ u₀` and `v - Π v` is orthogonal to the features
  have hdecomp : ∀ v : S → ℝ, ∀ u : ι → ℝ,
      weightedPairing π (v - Φ *ᵥ u) (v - Φ *ᵥ u) =
        weightedPairing π (v - weightedProjection Φ π *ᵥ v) (v - weightedProjection Φ π *ᵥ v) +
          weightedPairing π (weightedProjection Φ π *ᵥ v - Φ *ᵥ u)
            (weightedProjection Φ π *ᵥ v - Φ *ᵥ u) := by
    intro v u
    have h := weightedPairing_add_mulVec (mulVec_sub_weightedProjection hπ hΦ v)
      ((Φᵀ * diagonal π * Φ)⁻¹ *ᵥ ((Φᵀ * diagonal π) *ᵥ v) - u)
    rw [mulVec_sub, ← weightedProjection_mulVec_eq, sub_add_sub_cancel] at h
    exact h
  have hproj : ∀ w : S → ℝ, √(weightedPairing π (weightedProjection Φ π *ᵥ w)
      (weightedProjection Φ π *ᵥ w)) ≤ √(weightedPairing π w w) := by
    intro w
    have h := hdecomp w 0
    rw [mulVec_zero, sub_zero, sub_zero] at h
    refine Real.sqrt_le_sqrt ?_
    rw [h]
    linarith [weightedPairing_self_nonneg hπ0 (w - weightedProjection Φ π *ᵥ w)]
  refine ⟨isUnit_gram hπ hΦ, fun v ↦ ⟨⟨_, weightedProjection_mulVec_eq Φ π v⟩, fun u ↦ ⟨?_, ?_⟩⟩,
    fun hι ↦ ?_, ?_, fun J K ↦ ⟨?_, ?_⟩, fun h J K ↦ ?_⟩
  · refine Real.sqrt_le_sqrt ?_
    rw [hdecomp v u]
    linarith [weightedPairing_self_nonneg hπ0 (weightedProjection Φ π *ᵥ v - Φ *ᵥ u)]
  · intro heq
    have h2 := (Real.sqrt_inj (weightedPairing_self_nonneg hπ0 _)
      (weightedPairing_self_nonneg hπ0 _)).1 heq
    rw [hdecomp v u, add_eq_left] at h2
    by_contra hne
    exact (weightedPairing_self_pos hπ (fun h ↦ hne (sub_eq_zero.1 h).symm)).ne' h2
  · have h0 : Φ * (Φᵀ * diagonal π * Φ)⁻¹ = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [weightedProjection, h0, Matrix.zero_mul, Matrix.zero_mul]
  · rw [div_lt_one (by linarith)]
    nlinarith
  · rw [← mulVec_sub]
    exact hproj _
  · rw [lambdaReturnOperator_sub_lambdaReturnOperator hP hγ0 hγ1 hl0 hl1 g J K,
      sqrt_weightedPairing_smul hπ0, abs_of_nonneg (mul_nonneg hγ0 (by linarith)),
      div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_left
      (sqrt_weightedPairing_inv_mulVec_le hP hπ0 hπP hq0 hq1 (J - K))
      (mul_nonneg hγ0 (sub_nonneg.2 hl1))
    linarith
  · have h0 : γ * (1 - lam) = 0 := by
      rcases h with h | h <;> simp [h]
    have h1 := lambdaReturnOperator_sub_lambdaReturnOperator hP hγ0 hγ1 hl0 hl1 g J K
    rw [h0, zero_smul, sub_eq_zero] at h1
    rw [h1]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

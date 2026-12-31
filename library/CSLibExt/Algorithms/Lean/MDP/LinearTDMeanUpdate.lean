/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GradientTemporalDifference
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The mean linear TD(0) update and the feature norms

Linear TD(0) predicts the value of a state $s$ by $V_\theta(s) = \langle \phi(s), \theta \rangle$
for features $\phi(s) \in \mathbb R^d$. When the state $s$ is drawn from weights $\pi$ and the
next state $s'$ from a transition matrix $P$, the mean update direction is
$\bar g(\theta) = \mathbb E[(R(s, s') + \gamma V_\theta(s') - V_\theta(s))\phi(s)]$. This file
shows that $\bar g(\theta) = \Phi^\top D (T V_\theta - V_\theta)$, the features weighted by the
Bellman residual, and that the stationary norm $\lVert V_\theta \rVert_D$ of a prediction is
comparable with $\lVert \theta \rVert_2$ when the features have norm at most $1$.

* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.linearTDMeanUpdate`: the mean update direction.
* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.linearTDMeanUpdate_eq`: the Bellman residual
  identity.
* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.sqrt_mul_norm_le_and_le_norm`: the norm
  equivalence $\sqrt\omega \lVert \theta \rVert_2 \le \lVert V_\theta \rVert_D$ and
  $\lVert V_\theta \rVert_D \le \lVert \theta \rVert_2$.

The stationary norm is the square root of the weighted pairing of
`MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap`.

## References

* J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning
  with linear function approximation*, Operations Research 69(3) (2021), 950–973,
  <https://doi.org/10.1287/opre.2020.2024>.
-/

@[expose] public section

open Finset Matrix MathlibExt.Probability.AbsoluteSpectralGap
open Cslib.Algorithms.Lean.MarkovDecision.GradientTemporalDifference (tdTarget tdOp tdDir)
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S : Type*} [Fintype S] {d : ℕ}

/-- **Mean linear TD(0) update. For a finite set $S$, a real $S \times S$ matrix $P$, a real vector
$\pi$ on $S$, a reward $R : S \times S \to \mathbb R$, a discount $\gamma \in \mathbb R$, features
$\phi : S \to \mathbb R^d$ and a parameter $\theta \in \mathbb R^d$, with
$V_\theta(s) = \langle \phi(s), \theta \rangle$ and
$\delta(s, s') = R(s, s') + \gamma V_\theta(s') - V_\theta(s)$, the mean update direction is
$\bar g(\theta) = \sum_{s, s'} \pi(s) P(s, s') \delta(s, s') \phi(s)$.**
When $\pi$ is a probability vector and $P$ a stochastic matrix, it is the mean of
$(R(s, s') + \gamma V_\theta(s') - V_\theta(s))\phi(s)$ for $s$ drawn from $\pi$ and $s'$ drawn
from $P(s, \cdot)$.

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, §3; introduced here, as notation. -/
noncomputable def linearTDMeanUpdate (P : Matrix S S ℝ) (π : S → ℝ) (R : S → S → ℝ) (γ : ℝ)
    (φ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s, ∑ s', (π s * P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ - ⟪φ s, θ⟫_ℝ)) • φ s

/-- **Bellman residual identity for the mean linear TD update. Let $S$ be a finite set with
decidable equality, $P$ a real $S \times S$ matrix whose rows sum to $1$, $\pi$ a real vector on
$S$, $R : S \times S \to \mathbb R$ a reward, $\gamma \in \mathbb R$ a discount,
$\phi : S \to \mathbb R^d$ features, $\Phi$ the $S \times d$ matrix with rows $\phi(s)^\top$,
$D = \operatorname{diag}(\pi)$, $V_\theta(s) = \langle \phi(s), \theta \rangle$ and
$(T V)(s) = \sum_{s'} P(s, s')(R(s, s') + \gamma V(s'))$ the Bellman operator. Then the mean update
direction satisfies $\bar g(\theta) = \sum_s \pi(s) ((T V_\theta)(s) - V_\theta(s))\,\phi(s)$, that
is, $\bar g(\theta) = \Phi^\top D (T V_\theta - V_\theta)$.** No sign condition on $P$ or $\pi$ is
needed.

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, §3, equation (3), in substance. -/
theorem linearTDMeanUpdate_eq [DecidableEq S] {P : Matrix S S ℝ} (hP : ∀ s, ∑ s', P s s' = 1)
    (π : S → ℝ) (R : S → S → ℝ) (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    linearTDMeanUpdate P π R γ φ θ =
      ∑ s, (π s * ((∑ s', P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ)) - ⟪φ s, θ⟫_ℝ)) • φ s ∧
    WithLp.ofLp (linearTDMeanUpdate P π R γ φ θ) =
      (Matrix.of fun s k ↦ φ s k)ᵀ *ᵥ (diagonal π *ᵥ
        ((fun s ↦ ∑ s', P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ)) - fun s ↦ ⟪φ s, θ⟫_ℝ)) := by
  have h1 : linearTDMeanUpdate P π R γ φ θ =
      ∑ s, (π s * ((∑ s', P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ)) - ⟪φ s, θ⟫_ℝ)) • φ s := by
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_smul]
    congr 1
    have h := hP s
    calc ∑ s', π s * P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ - ⟪φ s, θ⟫_ℝ)
        = π s * (∑ s', P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ) - (∑ s', P s s') * ⟪φ s, θ⟫_ℝ) := by
          rw [sum_mul, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun s' _ ↦ by ring
      _ = π s * (∑ s', P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ) - ⟪φ s, θ⟫_ℝ) := by rw [h, one_mul]
  refine ⟨h1, ?_⟩
  rw [h1, show ∀ w : S → ℝ, diagonal π *ᵥ w = fun s ↦ π s * w s from
    fun w ↦ funext fun s ↦ mulVec_diagonal π w s]
  ext k
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, transpose_apply, of_apply, Pi.sub_apply]
  exact sum_congr rfl fun s _ ↦ by ring

/-- **The mean update in operator form. For a finite set $S$, a real $S \times S$ matrix $P$ whose
rows sum to $1$, a real vector $\pi$ on $S$, a reward $R : S \times S \to \mathbb R$,
$\gamma \in \mathbb R$, features $\phi : S \to \mathbb R^d$ and $\theta \in \mathbb R^d$, with the
expected reward $\bar r(s) = \sum_{s'} P(s, s') R(s, s')$ of a state, the mean update direction is
$\bar g(\theta) = b - A\theta$, where $b = \sum_s \pi(s) \bar r(s) \phi(s)$ and
$A\theta = \sum_s \pi(s) \langle \psi(s), \theta \rangle \phi(s)$ with
$\psi(s) = \phi(s) - \gamma \sum_{s'} P(s, s') \phi(s')$ are the target and the map of the expected
TD(0) step.**

Source: derived here. -/
theorem linearTDMeanUpdate_eq_tdTarget_sub_tdOp {P : Matrix S S ℝ} (hP : ∀ s, ∑ s', P s s' = 1)
    (π : S → ℝ) (R : S → S → ℝ) (γ : ℝ) (φ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    linearTDMeanUpdate P π R γ φ θ =
      tdTarget φ π (fun s ↦ ∑ s', P s s' * R s s') - tdOp P γ φ π θ := by
  simp only [linearTDMeanUpdate, tdTarget, tdOp, tdDir, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_smul, smul_smul, ← sub_smul]
  congr 1
  rw [inner_sub_left, real_inner_smul_left, sum_inner]
  simp only [real_inner_smul_left]
  have e : ∀ s', π s * P s s' * (R s s' + γ * ⟪φ s', θ⟫_ℝ - ⟪φ s, θ⟫_ℝ) =
      π s * (P s s' * R s s') + π s * γ * (P s s' * ⟪φ s', θ⟫_ℝ) - π s * ⟪φ s, θ⟫_ℝ * P s s' :=
    fun s' ↦ by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hP s, mul_one]
  ring

/-- **Feature norm equivalence for linear TD. Let $S$ be a finite set, $\pi$ a probability vector
on $S$, $\phi : S \to \mathbb R^d$ features with $\lVert \phi(s) \rVert_2 \le 1$ for every $s$,
$\Sigma = \sum_s \pi(s) \phi(s) \phi(s)^\top$, and $\omega \in \mathbb R$ with
$\theta^\top \Sigma \theta \ge \omega \lVert \theta \rVert_2^2$ for every $\theta$. With
$V_\theta(s) = \langle \phi(s), \theta \rangle$ and
$\lVert f \rVert_D = (\sum_s \pi(s) f(s)^2)^{1/2}$, every $\theta \in \mathbb R^d$ satisfies
$\sqrt\omega \lVert \theta \rVert_2 \le \lVert V_\theta \rVert_D \le \lVert \theta \rVert_2$.**
The smallest eigenvalue of $\Sigma$ is such an $\omega$; no sign condition on $\omega$ is needed,
with $\sqrt\omega = 0$ for $\omega < 0$. Here
$\theta^\top \Sigma \theta = \sum_s \pi(s) \langle \phi(s), \theta \rangle^2$.

Source: J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference
learning with linear function approximation*, Operations Research 69(3) (2021), 950–973,
<https://doi.org/10.1287/opre.2020.2024>, §2, Lemma 1, in substance. -/
theorem sqrt_mul_norm_le_and_le_norm {π : S → ℝ} (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    {φ : S → EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, ‖φ s‖ ≤ 1) {ω : ℝ}
    (hω : ∀ θ : EuclideanSpace ℝ (Fin d), ω * ‖θ‖ ^ 2 ≤ ∑ s, π s * ⟪φ s, θ⟫_ℝ ^ 2)
    (θ : EuclideanSpace ℝ (Fin d)) :
    √ω * ‖θ‖ ≤ √(weightedPairing π (fun s ↦ ⟪φ s, θ⟫_ℝ) (fun s ↦ ⟪φ s, θ⟫_ℝ)) ∧
      √(weightedPairing π (fun s ↦ ⟪φ s, θ⟫_ℝ) (fun s ↦ ⟪φ s, θ⟫_ℝ)) ≤ ‖θ‖ := by
  have hwp : weightedPairing π (fun s ↦ ⟪φ s, θ⟫_ℝ) (fun s ↦ ⟪φ s, θ⟫_ℝ) =
      ∑ s, π s * ⟪φ s, θ⟫_ℝ ^ 2 := by
    rw [weightedPairing_eq_sum]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [hwp]
  constructor
  · rcases le_or_gt ω 0 with h0 | h0
    · rw [Real.sqrt_eq_zero'.2 h0, zero_mul]
      exact Real.sqrt_nonneg _
    · rw [← Real.sqrt_sq (norm_nonneg θ), ← Real.sqrt_mul h0.le]
      exact Real.sqrt_le_sqrt (hω θ)
  · rw [← Real.sqrt_sq (norm_nonneg θ)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ s, π s * ⟪φ s, θ⟫_ℝ ^ 2 ≤ ∑ s, π s * ‖θ‖ ^ 2 := sum_le_sum fun s _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hπ0 s)
          have h := abs_real_inner_le_norm (φ s) θ
          have h2 : ‖φ s‖ * ‖θ‖ ≤ ‖θ‖ := by
            have := mul_le_mul_of_nonneg_right (hφ s) (norm_nonneg θ)
            rwa [one_mul] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h.trans h2) 2
      _ = ‖θ‖ ^ 2 := by rw [← sum_mul, hπ1, one_mul]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

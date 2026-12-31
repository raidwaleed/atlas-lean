/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Consistency, stability and convergence of a linear scheme

The notions of the Lax–Richtmyer theory of linear time-stepping schemes. Let `B` be a Banach
space over an `RCLike` scalar field `𝕜`.

* `WellPosedLinearProblem 𝕜 B T`: a well-posed linear initial value problem on `[0, T]`,
  `T > 0`, given by its solution operators `E t`, `0 ≤ t ≤ T`, on a Banach space `B`.
* `LinearScheme 𝕜 B k₀`: a family of bounded linear operators `S_k` on `B` for time steps
  `k ∈ (0, k₀]`, `k₀ > 0`, used as `v^{n+1} = S_k v^n`.
* `LinearScheme.IsConsistent`, `LinearScheme.IsConsistentOfOrder`, `LinearScheme.IsConvergent`
  and `LinearScheme.IsStable`: consistency (of order `p > 0`) with a problem, convergence to its
  solutions, and stability on a positive time horizon.

Both families are indexed by all real numbers, so that no subtypes appear. Values of `E t` for
`t ∉ [0, T]` and of `S_k` for `k ∉ (0, k₀]` are unconstrained, and none of the four predicates
depends on them. All limits in the time step are taken as `k → 0` through positive values.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, Section 4.2 (not read; unverified).
-/

@[expose] public section

open Filter Set Topology

namespace MathlibExt.Analysis.Numerical

/-- **Well-posed linear initial value problem** on `[0, T]` with `T > 0`, given by its solution
operators on a Banach space `B` over `𝕜`: bounded linear operators `E t`, `0 ≤ t ≤ T`, with
`E 0 = I`, `E (t + t') = E t ∘ E t'` whenever `t`, `t'` and `t + t'` lie in `[0, T]`,
`t ↦ E t u₀` continuous on `[0, T]` for every `u₀ ∈ B`, and `sup_{0 ≤ t ≤ T} ‖E t‖ < ∞`. The
solution with initial data `u₀` is `t ↦ E t u₀`. The family `E` is indexed by all real `t`; its
values for `t ∉ [0, T]` are unconstrained. -/
structure WellPosedLinearProblem (𝕜 : Type*) [RCLike 𝕜] (B : Type*) [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [CompleteSpace B] (T : ℝ) where
  /-- The solution operator `E t`, used for `0 ≤ t ≤ T`. -/
  E : ℝ → B →L[𝕜] B
  /-- The final time is positive. -/
  T_pos : 0 < T
  /-- `E 0` is the identity. -/
  E_zero : E 0 = ContinuousLinearMap.id 𝕜 B
  /-- The semigroup property on `[0, T]`. -/
  E_add : ∀ t t' : ℝ, t ∈ Icc 0 T → t' ∈ Icc 0 T → t + t' ∈ Icc 0 T →
    E (t + t') = (E t).comp (E t')
  /-- Each solution `t ↦ E t u₀` is continuous on `[0, T]`. -/
  continuousOn_apply : ∀ u₀ : B, ContinuousOn (fun t => E t u₀) (Icc 0 T)
  /-- The operator norms `‖E t‖`, `0 ≤ t ≤ T`, are bounded. -/
  bounded : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖E t‖ ≤ M

/-- **Linear scheme.** A linear scheme on the Banach space `B` assigns a bounded linear map `S_k`
to each step `0 < k ≤ k₀`, where `k₀ > 0`. It is used as `v^{n+1} = S_k v^n`, so that
`v^n = S_k^n v^0`; any spatial mesh is a fixed function of `k`. The family `step` is indexed by
all real `k`; its values for `k ∉ (0, k₀]` are unconstrained, and none of the predicates below
depends on them. -/
structure LinearScheme (𝕜 : Type*) [RCLike 𝕜] (B : Type*) [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [CompleteSpace B] (k₀ : ℝ) where
  /-- The one-step operator `S_k`, used for `0 < k ≤ k₀`. -/
  step : ℝ → B →L[𝕜] B
  /-- The maximal time step is positive. -/
  k₀_pos : 0 < k₀

namespace LinearScheme

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [CompleteSpace B] {k₀ T : ℝ}

/-- **Consistency.** The scheme `S` is consistent with the problem `P` on `[0, T]` if there is a
dense subspace `D ⊆ B` with `E t D ⊆ D` for every `t ∈ [0, T]` such that for every `u₀ ∈ D`
$$\sup_{0 \le t \le T - k} \frac{\|E(t + k)u_0 - S_k E(t) u_0\|}{k} \to 0
\quad \text{as } k \to 0^+.$$
The convergence of the supremum to `0` is written out: for each `ε > 0` and all small enough
`k > 0`, every quotient with `0 ≤ t ≤ T - k` is at most `ε`. -/
def IsConsistent (S : LinearScheme 𝕜 B k₀) (P : WellPosedLinearProblem 𝕜 B T) : Prop :=
  ∃ D : Submodule 𝕜 B, Dense (D : Set B) ∧ (∀ t ∈ Icc 0 T, ∀ u ∈ D, P.E t u ∈ D) ∧
    ∀ u₀ ∈ D, ∀ ε > 0, ∀ᶠ k in 𝓝[>] 0, ∀ t ∈ Icc 0 (T - k),
      ‖P.E (t + k) u₀ - S.step k (P.E t u₀)‖ / k ≤ ε

/-- **Consistency of order `p > 0`.** The scheme `S` is consistent of order `p` with the problem
`P` on `[0, T]` if `0 < p` and there is a dense subspace `D ⊆ B` with `E t D ⊆ D` for every
`t ∈ [0, T]` such that for every `u₀ ∈ D` the supremum
$$\sup_{0 \le t \le T - k} \frac{\|E(t + k)u_0 - S_k E(t) u_0\|}{k}$$
is `O(k ^ p)` as `k → 0⁺`: there is a constant `C`, depending on `u₀`, such that for all small
enough `k > 0` every quotient with `0 ≤ t ≤ T - k` is at most `C * k ^ p`. -/
def IsConsistentOfOrder (S : LinearScheme 𝕜 B k₀) (P : WellPosedLinearProblem 𝕜 B T) (p : ℝ) :
    Prop :=
  0 < p ∧ ∃ D : Submodule 𝕜 B, Dense (D : Set B) ∧ (∀ t ∈ Icc 0 T, ∀ u ∈ D, P.E t u ∈ D) ∧
    ∀ u₀ ∈ D, ∃ C : ℝ, ∀ᶠ k in 𝓝[>] 0, ∀ t ∈ Icc 0 (T - k),
      ‖P.E (t + k) u₀ - S.step k (P.E t u₀)‖ / k ≤ C * k ^ p

/-- **Convergence.** The scheme `S` is convergent to the problem `P` on `[0, T]` if for every
`u₀ ∈ B`, every `t ∈ [0, T]`, every sequence of time steps `k_j ∈ (0, k₀]` with `k_j → 0` and every
sequence of integers `n_j ≥ 0` with `n_j k_j → t`, we have `‖S_{k_j}^{n_j} u₀ - E t u₀‖ → 0`. -/
def IsConvergent (S : LinearScheme 𝕜 B k₀) (P : WellPosedLinearProblem 𝕜 B T) : Prop :=
  ∀ u₀ : B, ∀ t ∈ Icc 0 T, ∀ (k : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, k j ∈ Ioc 0 k₀) →
    Tendsto k atTop (𝓝 0) → Tendsto (fun j => (n j : ℝ) * k j) atTop (𝓝 t) →
      Tendsto (fun j => ‖(S.step (k j) ^ n j) u₀ - P.E t u₀‖) atTop (𝓝 0)

/-- **Stability.** For `T > 0`, a scheme is stable on `[0, T]` if some `0 < τ ≤ k₀` and some `C`
satisfy `‖S_k^n‖ ≤ C` for every `0 < k < τ` and every `n : ℕ` with `n k ≤ T` (then `0 ≤ n k`
holds automatically). The condition `0 < T` is part of the definition, so no scheme is stable on
`[0, T]` for `T ≤ 0`. Steps `k ≥ τ` are unrestricted, and the notion refers only to the scheme
and to `T`, not to any problem. -/
def IsStable (S : LinearScheme 𝕜 B k₀) (T : ℝ) : Prop :=
  0 < T ∧ ∃ τ ∈ Ioc 0 k₀, ∃ C : ℝ, ∀ k ∈ Ioo 0 τ, ∀ n : ℕ, (n : ℝ) * k ≤ T → ‖S.step k ^ n‖ ≤ C

end LinearScheme

end MathlibExt.Analysis.Numerical

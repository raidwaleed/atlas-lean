/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi
import Mathlib.Topology.Order.Compact

/-!
# The geometric series on the unit polydisc

For $z = (z_1, \dots, z_n)$ with $|z_j| < 1$ for every $j$, the series
$\sum_{\alpha \in \mathbb{N}_0^n} z^\alpha$ over the multi-indices $\alpha$, with
$z^\alpha = \prod_j z_j^{\alpha_j}$, has the sum $\prod_j (1 - z_j)^{-1}$, and the series of
absolute values converges uniformly on each compact subset of the open unit polydisc.

## Main results

* `MathlibExt.Analysis.SpecificLimits.hasSum_prod_pow_of_norm_lt_one`: the sum, over every complete
  normed field and in every dimension.
* `MathlibExt.Analysis.SpecificLimits.tendstoUniformlyOn_sum_norm_prod_pow`: the uniform convergence
  of the series of norms on compact subsets of the open unit polydisc, over every normed field and
  in every dimension.
* `MathlibExt.Analysis.SpecificLimits.geometric_series_unit_polydisc`: both, for complex
  coordinates and $n \ge 1$.

## Conventions

* The multi-indices are the functions `Fin n → ℕ`, and the series are unconditional sums
  (`HasSum`, over finite sets of multi-indices ordered by inclusion).
* Uniform convergence is `TendstoUniformlyOn` of the same finite partial sums, along `atTop` on
  `Finset (Fin n → ℕ)`.
* The open unit polydisc is the set of the `z` with `‖z j‖ < 1` for every `j`.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables*][lebl2026scv] (not read; unverified)
-/

public section

open Filter Topology

namespace MathlibExt.Analysis.SpecificLimits

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **The geometric series in several variables.** Let $\mathbb{K}$ be a complete normed field, let
$n \in \mathbb{N}$, and let $z = (z_1, \dots, z_n) \in \mathbb{K}^n$ with $|z_j| < 1$ for every $j$.
For a tuple $\alpha = (\alpha_1, \dots, \alpha_n)$ of nonnegative integers write
$z^\alpha = \prod_{j=1}^n z_j^{\alpha_j}$. Then the series
$\sum_{\alpha \in \mathbb{N}_0^n} z^\alpha$ converges unconditionally, with sum
$\prod_{j=1}^n (1 - z_j)^{-1}$.

This is `MetaMathlibExt.hasSum_prod_pi_of_summable_norm` for the one-variable geometric series
`hasSum_geometric_of_norm_lt_one` in each coordinate. -/
theorem hasSum_prod_pow_of_norm_lt_one [CompleteSpace 𝕜] {n : ℕ} (z : Fin n → 𝕜)
    (hz : ∀ j, ‖z j‖ < 1) :
    HasSum (fun α : Fin n → ℕ => ∏ j, z j ^ α j) (∏ j, (1 - z j)⁻¹) :=
  MetaMathlibExt.hasSum_prod_pi_of_summable_norm
    (fun j => by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hz j))
    fun j => hasSum_geometric_of_norm_lt_one (hz j)

/-- **Uniform convergence of the series of norms on compact sets.** Let $\mathbb{K}$ be a normed
field, let $n \in \mathbb{N}$, and let $K \subseteq \mathbb{K}^n$ be a compact set with $|z_j| < 1$
for every $z \in K$ and every $j$. For a tuple $\alpha$ of $n$ nonnegative integers write
$z^\alpha = \prod_{j=1}^n z_j^{\alpha_j}$. Then the series $\sum_{\alpha \in \mathbb{N}_0^n}
|z^\alpha|$ converges uniformly on $K$: its finite partial sums, over the finite sets of
multi-indices ordered by inclusion, converge to its sum uniformly on $K$.

The statement is over every normed field.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.2, p. 20)][lebl2026scv], which is
stated there for $\mathbb{C}$ (not read; unverified). -/
theorem tendstoUniformlyOn_sum_norm_prod_pow {n : ℕ} {K : Set (Fin n → 𝕜)} (hK : IsCompact K)
    (hK₁ : ∀ z ∈ K, ∀ j, ‖z j‖ < 1) :
    TendstoUniformlyOn
      (fun (s : Finset (Fin n → ℕ)) (z : Fin n → 𝕜) => ∑ α ∈ s, ‖∏ j, z j ^ α j‖)
      (fun z => ∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖) atTop K := by
  obtain ⟨r, hr₀, hr₁, hrK⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ∀ j, ‖z j‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨w, hwK, hw⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖w‖, norm_nonneg _, (pi_norm_lt_iff one_pos).2 (hK₁ w hwK),
        fun z hz j => (norm_le_pi_norm z j).trans (hw hz)⟩
  have hu : Summable fun α : Fin n → ℕ => ∏ j : Fin n, r ^ α j :=
    (MetaMathlibExt.hasSum_prod_pi (fun _ k => pow_nonneg hr₀ k) fun _ =>
      hasSum_geometric_of_lt_one hr₀ hr₁).summable
  refine tendstoUniformlyOn_tsum hu fun α z hz => ?_
  rw [norm_norm, norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hrK z hz j) _

/-- **The geometric series on the unit polydisc.** Let $n \ge 1$ and let
$z = (z_1, \ldots, z_n)$ lie in the unit polydisc, so that $|z_j| < 1$ for each $j$. For
$\alpha = (\alpha_1, \ldots, \alpha_n)$ a tuple of nonnegative integers, write
$z^\alpha = \prod_{j=1}^n z_j^{\alpha_j}$. Then

$$\sum_{\alpha \in \mathbb{N}_0^n} z^\alpha = \prod_{j=1}^n \frac{1}{1 - z_j}.$$

The coordinate exponents vary independently. The series of absolute values converges uniformly on
each compact subset of the open polydisc, and the sum does not depend on how the multi-indices are
enumerated. The bound $n \ge 1$ is an assumption of the setting; the conclusion does not use it.

It is the case of complex coordinates of `hasSum_prod_pow_of_norm_lt_one` and
`tendstoUniformlyOn_sum_norm_prod_pow`.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.2, pp. 19–20)
(not read; unverified)][lebl2026scv]. -/
theorem geometric_series_unit_polydisc {n : ℕ} (_hn : 1 ≤ n) :
    (∀ z : Fin n → ℂ, (∀ j, ‖z j‖ < 1) →
      HasSum (fun α : Fin n → ℕ => ∏ j, z j ^ α j) (∏ j, (1 - z j)⁻¹)) ∧
    ∀ K : Set (Fin n → ℂ), IsCompact K → (∀ z ∈ K, ∀ j, ‖z j‖ < 1) →
      TendstoUniformlyOn (fun (s : Finset (Fin n → ℕ)) (z : Fin n → ℂ) =>
        ∑ α ∈ s, ‖∏ j, z j ^ α j‖) (fun z => ∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖) atTop K :=
  ⟨fun z hz => hasSum_prod_pow_of_norm_lt_one z hz,
    fun _ hK hK₁ => tendstoUniformlyOn_sum_norm_prod_pow hK hK₁⟩

end MathlibExt.Analysis.SpecificLimits

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FreelyJointedChainComplete
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tests for freely jointed chain Langevin asymptotics

1. **Positive nonzero test**: for $n = 3$, $k_B = 1$, $T = 2$, $\ell = 1$, and $e = (1, 0, 0)$,
   `langevin_asymptotics` yields all four weak- and strong-force asymptotic laws, including the
   inverse spring law $f - 2 \langle r \rangle(f) = O(\langle r \rangle(f)^3)$ as $f \to 0$.
2. **Genuine negative boundary test**: dropping only `0 < n` (taking $n = 0$ with $k_B = T = \ell
   = 1$ and $\|e\| = 1$), `meanExtension 0 1 1 1 e f = 0` identically, so the inverse spring law
   `f - 3 k_B T ⟨r⟩(f) / (n ℓ²) = O(⟨r⟩(f)³)` as `f → 0` genuinely fails.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.FreelyJointedChainComplete

open Filter Topology Asymptotics
open WantedExt.Biology.Biophysics.FreelyJointedChainWanted

/-- Unit basis vector $e_0 = (1, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def e0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![1, 0, 0]

private lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0, Fin.sum_univ_three]

/-- Positive nonzero test for all four asymptotic statements of `langevin_asymptotics` at
$n = 3, k_B = 1, T = 2, \ell = 1, e = e_0$. -/
theorem freelyJointedChain_positive_asymptotics :
    (fun φ => langevin φ - φ / 3) =O[𝓝 0] (fun φ => φ ^ 3) ∧
      (fun f => meanExtension 3 1 2 1 e0 f - (3 : ℕ) * 1 ^ 2 * f / (3 * 1 * 2)) =O[𝓝 0]
        (fun f => f ^ 3) ∧
      (fun f => f - 3 * 1 * 2 * meanExtension 3 1 2 1 e0 f / ((3 : ℕ) * 1 ^ 2)) =O[𝓝 0]
        (fun f => meanExtension 3 1 2 1 e0 f ^ 3) ∧
      (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    langevin_asymptotics 3 1 2 1 zero_lt_one zero_lt_two zero_lt_one e0 norm_e0
  exact ⟨h1, h2, h3 (by decide), h4⟩

/-- Genuine negative boundary test: dropping only `0 < n` (at $n = 0$, $k_B = T = \ell = 1$,
$e = e_0$), `meanExtension` is identically zero, so the inverse spring law
`f - 3 * 1 * 1 * meanExtension 0 1 1 1 e0 f / (0 * 1^2) = O(meanExtension 0 1 1 1 e0 f ^ 3)`
as `f → 0` genuinely fails. -/
theorem freelyJointedChain_zero_segments_inverse_fails :
    ¬ ((fun f => f - 3 * 1 * 1 * meanExtension 0 1 1 1 e0 f / ((0 : ℕ) * 1 ^ 2)) =O[𝓝 0]
        (fun f => meanExtension 0 1 1 1 e0 f ^ 3)) := by
  intro hbigO
  have hme0 : ∀ f : ℝ, meanExtension 0 1 1 1 e0 f = 0 := fun f => by
    have h := (partitionFunction_and_meanExtension 0 1 1 1
      zero_lt_one zero_lt_one zero_lt_one e0 norm_e0 f).2.2
    simpa using h
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbigO
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  have hhalf : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hbound := hball hhalf
  simp only [hme0, mul_zero, zero_div, sub_zero, zero_pow (by decide : 3 ≠ 0),
    norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hbound
  linarith

end DomainsTest.Biology.Biophysics.FreelyJointedChainComplete

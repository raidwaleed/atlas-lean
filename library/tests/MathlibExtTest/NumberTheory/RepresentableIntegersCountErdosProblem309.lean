/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309

/-! # The asymptotic count of integers that are sums of distinct unit fractions -/

open MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309Wanted
open Filter Topology Asymptotics

-- The statement with both definitions unfolded.
example : Tendsto (fun N : ℕ => (Set.ncard {m : ℕ | 0 < m ∧ ∃ S ⊆ Finset.Icc 1 N,
    ∑ n ∈ S, (1 : ℚ) / n = m} : ℝ) / Real.log N) atTop (𝓝 1) :=
  representableCountAsymptotic_holds

-- The count is asymptotically equivalent to the logarithm.
example : IsEquivalent atTop (fun N : ℕ => (representableCount N : ℝ))
    fun N : ℕ => Real.log N := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr representableCountAsymptotic_holds
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
    with N hN using hN.ne'

-- The limit alone refutes the second question, `F(N) = o(log N)`.
example : ¬ representableCountLittleO := fun h =>
  zero_ne_one (tendsto_nhds_unique h.tendsto_div_nhds_zero representableCountAsymptotic_holds)

-- Eventually more than 99% of `log N` integers are representable, so the count is unbounded.
example : ∀ᶠ N : ℕ in atTop, (99 / 100 : ℝ) * Real.log N < representableCount N := by
  filter_upwards [representableCountAsymptotic_holds.eventually_const_lt
    (by norm_num : (99 / 100 : ℝ) < 1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with N h hN
  exact (lt_div_iff₀ hN).mp h

#print axioms representableCountAsymptotic_holds

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.FamilyFirmsComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Economics.FamilyFirmsComplete` -/

open MathlibExt.Economics.FamilyFirmsWanted

namespace DomainsTest.Economics.FamilyFirmsComplete

/-- Positive nonzero test (interior optimum): for `α = 1/2`, `vF = 1`, `vM = 4`, `B = 2`, `c = 1`,
`k = 10`, `w = 1/4`, `φbar = 1/2`, the unconstrained monitoring optimum is `α * vM / k = 1/5`,
which lies inside `[0, 1/2]` and maximizes both `monitoringPayoff` on `[0, 1/2]` and
`cappedMonitoringPayoff` on `[0, 1]`. -/
example :
    familyWelfare (1 / 2) 1 2 (1 / 4) = 3 ∧
    ConcaveOn ℝ Set.univ (monitoringPayoff (1 / 2) 4 10 (1 / 4) (1 / 2)) ∧
    IsMaxOn (monitoringPayoff (1 / 2) 4 10 (1 / 4) (1 / 2)) (Set.Icc 0 (1 / 2)) (1 / 5) ∧
    IsMaxOn (cappedMonitoringPayoff (1 / 2) 4 10 (1 / 4) (1 / 2)) (Set.Icc 0 1) (1 / 5) := by
  have h := founderManagement_payoffs_and_monitoring (1 / 2) 1 4 2 1 10 (1 / 4) (1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num)
  have hopt := h.2.2.2.2.2.2.2 (by norm_num)
  have hmin : min (1 / 2 : ℝ) ((1 / 2) * 4 / 10) = 1 / 5 := by norm_num
  refine ⟨?_, h.2.2.2.2.2.2.1, ?_, ?_⟩
  · have hfw := (h.2.2.1 (1 / 4) ⟨by norm_num, by norm_num⟩).2.2
    linarith
  · simpa only [hmin] using hopt.2.2.2.2.1
  · simpa only [hmin] using hopt.2.2.2.2.2

/-- Negative boundary test: dropping ONLY `hk : 0 < k` by setting `k = -10` (with all other
hypotheses holding: `α = 1/2 ∈ [0, 1]`, `φbar = 1/2 ∈ [0, 1]`, `vF = 1 < 3 = vM - c`,
`vM / k + c / vM = -3/20 < 1`, `0 ≤ vM`) makes `monitoringPayoff` strictly convex, falsifying both
`ConcaveOn` and global optimality at `α * vM / k`. -/
example :
    (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧ (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧
    (1 : ℝ) < 4 - 1 ∧ (4 : ℝ) / (-10) + 1 / 4 < 1 ∧ (0 : ℝ) ≤ 4 ∧
    ¬ ConcaveOn ℝ Set.univ (monitoringPayoff (1 / 2) 4 (-10) (1 / 4) (1 / 2)) ∧
    ¬ IsMaxOn (monitoringPayoff (1 / 2) 4 (-10) (1 / 4) (1 / 2)) Set.univ
        ((1 / 2) * 4 / (-10)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · intro hconc
    have h := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, monitoringPayoff] at h
    norm_num at h
  · intro hmax
    have h := hmax (Set.mem_univ (1 : ℝ))
    simp only [Set.mem_ofPred_eq, monitoringPayoff] at h
    norm_num at h

end DomainsTest.Economics.FamilyFirmsComplete

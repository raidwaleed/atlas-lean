/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Exchange.ExchangeExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Budget deviations and the role of positive prices -/

open Domains.Economics.ExchangeExamples

namespace DomainsTest.Economics.ExchangeExamples

-- The unilateral deviation need not clear the market with A's bundle.
example (z : Fin 2 → ℝ) (hz : 0 ≤ z) (hc : z 0 + z 1 ≤ 1) :
    (externalEconomy ![![0, 1], ![1, 0]]).utility 1 z ≤ -2 := by
  have hd := externality_inefficient.1.2.2.2.2 1
  have h := hd.2 z ⟨hz, by simpa [externalEconomy, dotProduct, Fin.sum_univ_two] using hc⟩
  convert h using 1
  norm_num [externalEconomy]

example : satiatedEconomy.IsWalrasianEquilibrium ![2, 3] satiatedEconomy.endowment :=
  satiated_inefficient.2.2.2.1 _ (by norm_num) (by norm_num)

-- With the second good free, B can afford a unit of it despite having no wealth.
example : ¬ satiatedEconomy.IsWalrasianEquilibrium ![1, 0] satiatedEconomy.endowment := by
  intro h
  have hd := h.2.2.2.2 1
  have hz : 0 ≤ (![0, 1] : Fin 2 → ℝ) := by
    rw [Pi.le_def, Fin.forall_fin_two]
    norm_num
  have hb := hd.2 ![0, 1] ⟨hz, by norm_num [dotProduct, Fin.sum_univ_two, satiatedEconomy]⟩
  norm_num [satiatedEconomy] at hb

end DomainsTest.Economics.ExchangeExamples

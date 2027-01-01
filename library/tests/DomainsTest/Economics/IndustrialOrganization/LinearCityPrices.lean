/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.IndustrialOrganization.LinearCityPrices
import Mathlib.Tactic.NormNum

/-!
# Tests for the linear city

* Two firms without costs at the two ends of the city have a price equilibrium, for the transport
  cost `1` per unit of distance. Both prices are `1`.
* Two firms at `1 / 3` and `2 / 3` have no price equilibrium, for the transport cost `t > 0` per
  unit of distance and the marginal cost `c ≥ 0`. -/

namespace DomainsTest.Economics.IndustrialOrganization.LinearCityPrices

open Domains.Economics.IndustrialOrganization.LinearCityPrices

example : IsPriceEquilibrium 1 0 0 0 1 1 := by
  have h := exists_isPriceEquilibrium_iff (t := 1) (c := 0) (a := 0) (b := 0) one_pos le_rfl le_rfl
    le_rfl (by norm_num)
  obtain ⟨p₁, p₂, h1⟩ := h.1.2 (by norm_num)
  obtain ⟨rfl, rfl⟩ := h.2.1 p₁ p₂ h1
  norm_num at h1
  exact h1

example {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    ¬ ∃ p₁ p₂, IsPriceEquilibrium t c (1 / 3) (1 / 3) p₁ p₂ := by
  rw [(exists_isPriceEquilibrium_iff ht hc (by norm_num) (by norm_num) (by norm_num)).2.2 rfl]
  norm_num

end DomainsTest.Economics.IndustrialOrganization.LinearCityPrices

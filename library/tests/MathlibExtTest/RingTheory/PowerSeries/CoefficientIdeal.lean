/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PowerSeries.CoefficientIdeal

/-! # Tests for content in the coefficient ring -/

open CoefficientIdeal PowerSeries

variable {R : Type*} [CommRing R]

-- An arbitrarily late coefficient can generate the unit ideal.
example (n : ℕ) : content ((X : PowerSeries R) ^ n) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨n, coeff_X_pow_self n⟩)

-- Use both estimates successively, without any finite-support condition.
example [IsNoetherianRing R] (f g : PowerSeries R) :
    content (f * g + f) ≤ content f * content g + content f :=
  (content_sum_product_le (f * g) f).1.trans (sup_le_sup (content_sum_product_le f g).2 le_rfl)

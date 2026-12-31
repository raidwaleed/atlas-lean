/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.SignedProductForms

open MetaMathlibExt.RegularOverpartitionDyadicDensity UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

-- At level 80, four factors with index five give a weight-two form with constant term one.
example : ∃ f : ModularForm (Gamma1 80) 2, PowerSeries.coeff 0 (qExpansion 1 f) = 1 := by
  obtain ⟨_, f, _, hf⟩ := signedProduct_form_of_dvd (L := 5) (N := 80) (m := 1) (s := 2)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨f, ?_⟩
  rw [hf, PowerSeries.coeff_map, (signedProduct_unit _ _ _).1, map_one]

-- The composite odd index thirty-three at level `16 * 33`, with eight factors in weight four.
example : ∃ f : ModularForm (Gamma1 528) 4, PowerSeries.coeff 0 (qExpansion 1 f) = 1 := by
  obtain ⟨_, f, _, hf⟩ := signedProduct_form_of_dvd (L := 33) (N := 528) (m := 2) (s := 3)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨f, ?_⟩
  rw [hf, PowerSeries.coeff_map, (signedProduct_unit _ _ _).1, map_one]

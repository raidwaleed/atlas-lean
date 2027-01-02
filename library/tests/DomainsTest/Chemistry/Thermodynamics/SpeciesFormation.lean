/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.SpeciesFormation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks for standard transformed formation energies
-/

open Domains.Chemistry.Thermodynamics

-- Nonzero standards for both free ions, three hydrogen and two magnesium atoms.
example : standardTransformedFormation 2 19 1 7 3 2 1 2 = 2 + 14 * Real.log 10 := by
  norm_num [standardTransformedFormation]
  ring

-- At unit relative concentration a species containing neither element needs no correction.
example (RT g gH gMg pH pMg : ℝ) : transformedFormation RT g gH gMg 0 0 pH pMg 1 = g := by
  simp [transformedFormation, standardTransformedFormation]

-- Even a neutral species with hydrogen retains an ionic-strength correction.
example (g pH : ℝ) :
    let u := fun I : ℝ => Real.sqrt I / (1 + 1.6 * Real.sqrt I)
    ¬ ∀ I ≥ 0, standardTransformedFormation 1 g (-u I) 0 2 0 pH 0 =
      standardTransformedFormation 1 g 0 0 2 0 pH 0 := by
  simpa using (standardTransformedFormation_debyeHuckel 1 g 2 pH 0 1 one_pos one_pos).2

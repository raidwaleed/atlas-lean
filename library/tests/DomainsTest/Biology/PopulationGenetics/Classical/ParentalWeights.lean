/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.ParentalWeights
import Mathlib.Tactic.NormNum

/-! # Boundary cases for the two fertility weights -/

open Domains.Biology.PopulationGenetics.FertilitySelection (zygoteLaw)
open Domains.Biology.PopulationGenetics.ParentalWeights

-- The other zero-rate case still has a positive denominator and a nonstandard law.
example : ∃ hm : 0 < mean 0 1 initial.val,
    let z := zygoteLaw initial initial (rates 0 1) hm
    z.val = ![2 / 7, 3 / 7, 2 / 7] ∧ z.val ≠ initial.val := by
  obtain ⟨hinit, -, -, -, hm, hz, hne⟩ := weighted_law_not_hw 0 1 zero_ne_one
  refine ⟨hm, by norm_num at hz; exact hz, ?_⟩
  rw [hinit]
  exact hne ⟨1 / 2, by norm_num⟩

-- A strict drop also occurs when opposite homozygotes have the smaller rate.
example : ∃ hm : 0 < mean 0 1 initial.val,
    mean 0 1 (zygoteLaw initial initial (rates 0 1) hm).val < mean 0 1 initial.val := by
  obtain ⟨hm, hgap, hpos⟩ := strict_drop_and_examples.1 0 1 zero_ne_one
  exact ⟨hm, sub_pos.mp (hgap.symm ▸ hpos)⟩

-- The positive-mean input to a second application of `zygoteLaw` is unavailable.
example : ∃ hm : 0 < mean 1 0 initial.val,
    let z := zygoteLaw initial initial (rates 1 0) hm
    ¬ 0 < ∑ i, ∑ j, z.val i * z.val j * rates 1 0 i j := by
  obtain ⟨hm, -, -, -, -, -, -, h⟩ := strict_drop_and_examples.2.1
  exact ⟨hm, h⟩

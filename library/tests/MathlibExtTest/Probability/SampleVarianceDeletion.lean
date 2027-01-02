/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SampleVarianceDeletion
import Mathlib.Tactic.NormNum

/-!
# Boundary cases for the sample variance under deletion
-/

open Finset MathlibExt

/-- For two observations each deletion leaves a singleton, so both decreases equal `F`. -/
example (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    let μ := (x 0 + x 1) / 2
    let F := (x 0 - μ) ^ 2 + (x 1 - μ) ^ 2
    F ^ 2 + F ^ 2 ≤ F := by
  have h := (sampleVariance_deletion_self_bound 2 x le_rfl hx).2
  simpa [Fin.sum_univ_two, show (2 : ℝ) - 1 = 1 by norm_num,
    show univ.erase (0 : Fin 2) = {1} by decide, show univ.erase (1 : Fin 2) = {0} by decide]
    using h

/-- A constant sample has zero variance, so deletion cannot leave a positive residual sum. -/
example {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (hc : c ∈ Set.Icc 0 1) (i : Fin n) :
    let b := (∑ _j ∈ univ.erase i, c) / ((n : ℝ) - 1)
    ∑ _j ∈ univ.erase i, (c - b) ^ 2 = 0 := by
  have h := ((sampleVariance_deletion_self_bound n (fun _ => c) hn (fun _ => hc)).1 i).1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  simpa [hn0] using sub_nonneg.mp h

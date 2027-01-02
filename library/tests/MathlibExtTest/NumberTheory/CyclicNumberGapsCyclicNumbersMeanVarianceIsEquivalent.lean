/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicNumberGapsCyclicNumbersMeanVarianceIsEquivalent
import Mathlib.Tactic.Ring

/-!
# Variance of cyclic numbers relative to the squared mean
-/

open Asymptotics Filter MetaMathlibExt

namespace MathlibExtTest.NumberTheory.CyclicNumberGapsCyclicNumbersMeanVarianceIsEquivalent

example :
    let c : ℕ → ℝ := fun n => (Nat.nth IsCyclicNumber (n - 1) : ℝ)
    let mean : ℕ → ℝ := fun n => (∑ i ∈ Finset.Icc 1 n, c i) / n
    let var : ℕ → ℝ := fun n => (∑ i ∈ Finset.Icc 1 n, (c i - mean n) ^ 2) / (n - 1)
    IsEquivalent atTop var (fun n => mean n ^ 2 / 3) := by
  intro c mean var
  obtain ⟨hm, hv⟩ := cyclicNumbers_mean_variance_isEquivalent
  refine hv.trans ?_
  have h3 : IsEquivalent atTop (fun _ : ℕ ↦ (3 : ℝ)) (fun _ ↦ 3) := by rfl
  have h := (hm.pow 2).div h3
  apply h.symm.congr_left
  filter_upwards with n
  change (c n / 2) ^ 2 / 3 = c n ^ 2 / 12
  ring

end MathlibExtTest.NumberTheory.CyclicNumberGapsCyclicNumbersMeanVarianceIsEquivalent

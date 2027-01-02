/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.Scales
import Mathlib.Tactic.NormNum

/-! # Checks for the factorial scales of phylogenetic networks -/

namespace DomainsTest.Biology.Phylogenetics.GeneralNetworkAsymptotics

open Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Asymptotics Filter

example : regularScale 0 0 = 1 := by norm_num [regularScale, Nat.factorial]

example : regularScale 2 2 = 720 := by norm_num [regularScale, Nat.factorial]

example : coeff 1 = Real.sqrt 2 / 4 ∧ coeff 2 = Real.sqrt 2 / 32 ∧
    coeff 3 = Real.sqrt 2 / 384 := by norm_num [coeff, Nat.factorial]

-- At one reticulation the two normalizations cancel.
example : (fun ℓ : ℕ => (vertexLabelledNormalCount 1 (2 * ℓ + 1) : ℝ)) ~[atTop]
    (fun ℓ => let n := 2 * ℓ + 1
              Real.sqrt 2 / 4 * (1 - (-1 : ℝ) ^ n) * (Real.sqrt 2 / Real.exp 1) ^ n *
                (n : ℝ) ^ (n + 1)) := by
  have h := normal_equiv.div (IsEquivalent.refl (u := fun _ => (2 : ℝ)))
  simp only [Pi.div_def, mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  apply h.trans
  simpa [coeff, Nat.add_assoc] using vertex_equiv 1 le_rfl

-- In the leaf scale at one reticulation the leading coefficient reduces to √2.
example : (fun ℓ : ℕ => (ℓ.factorial : ℝ) / (2 * ℓ + 1).factorial *
    (regularScale ℓ 2 / 2)) ~[atTop]
    (fun ℓ => Real.sqrt 2 * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ + 1)) := by
  have hc : (2 : ℝ) ^ 2 * (Real.sqrt 2 / 4) = Real.sqrt 2 := by ring
  simpa [coeff, Nat.add_assoc, hc] using leaf_equiv 1 le_rfl

end DomainsTest.Biology.Phylogenetics.GeneralNetworkAsymptotics

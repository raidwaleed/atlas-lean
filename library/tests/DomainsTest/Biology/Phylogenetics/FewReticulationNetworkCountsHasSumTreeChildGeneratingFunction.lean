/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsHasSumTreeChildGeneratingFunction

/-!
# Tests for the generating functions of tree-child networks with few reticulations

The three conjuncts of
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.hasSum_treeChildGeneratingFunction`
are evaluated at `z = 2 / 3`, where `1 - 2 * z ^ 2 = 1 / 9` has a rational square root.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsHasSumTreeChildGeneratingFunction

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

private theorem sqrt_eq : √(1 - 2 * (2 / 3) ^ 2 : ℝ) = 1 / 3 := by
  rw [show (1 - 2 * (2 / 3) ^ 2 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem rpow_eq (b : ℕ) : (1 - 2 * (2 / 3) ^ 2 : ℝ) ^ ((b : ℝ) / 2) = (1 / 3) ^ b := by
  rw [Real.rpow_div_two_eq_sqrt _ (by norm_num), sqrt_eq, Real.rpow_natCast]

/-- One reticulation. -/
example : HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 1 n : ℝ) * (2 / 3) ^ n / n.factorial)
    (16 / 3) := by
  convert (hasSum_treeChildGeneratingFunction (2 / 3) (by norm_num)).1 using 1
  rw [sqrt_eq, show (3 : ℝ) / 2 = (3 : ℕ) / 2 by norm_num, rpow_eq]
  norm_num

/-- Two reticulations. -/
example : HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 2 n : ℝ) * (2 / 3) ^ n / n.factorial)
    (5632 / 9) := by
  convert (hasSum_treeChildGeneratingFunction (2 / 3) (by norm_num)).2.1 using 1
  rw [sqrt_eq, show (7 : ℝ) / 2 = (7 : ℕ) / 2 by norm_num, rpow_eq]
  norm_num

/-- Three reticulations. -/
example : HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 3 n : ℝ) * (2 / 3) ^ n / n.factorial)
    (5312512 / 27) := by
  convert (hasSum_treeChildGeneratingFunction (2 / 3) (by norm_num)).2.2 using 1
  rw [sqrt_eq, show (11 : ℝ) / 2 = (11 : ℕ) / 2 by norm_num, rpow_eq]
  norm_num

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsHasSumTreeChildGeneratingFunction

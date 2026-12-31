/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.ComputerScience.LinearBlendSkinning
import Mathlib.Tactic.NormNum

/-!
# Linear blend skinning tests

* For identity rotations, weights one quarter and three quarters and translations zero and
  four units along the first axis, the first component of the blended translation is three.
* For the same inputs, the last homogeneous coordinate of the last column is one.
-/

namespace Domains.ComputerScience

open Matrix

private noncomputable def shift (j : Fin 2) : Fin 3 → ℝ :=
  if j = 0 then 0 else ![4, 0, 0]

example : (linearBlendSkinning (fun _ => 1) shift id ![1 / 4, 3 / 4]).val
    (Sum.inl 0) (Sum.inr ()) = 3 := by
  rw [(linearBlendSkinning (fun _ => 1) shift id ![1 / 4, 3 / 4]).property.1]
  norm_num [Fin.sum_univ_two, shift, replicateCol_apply]

example : (linearBlendSkinning (fun _ => 1) shift id ![1 / 4, 3 / 4]).val
    (Sum.inr ()) (Sum.inr ()) = 1 := by
  rw [(linearBlendSkinning (fun _ => 1) shift id ![1 / 4, 3 / 4]).property.2.2.2.1
    (by norm_num [Fin.sum_univ_two])]
  rfl

end Domains.ComputerScience

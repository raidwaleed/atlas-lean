/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AbelianMean

open BoundedContinuousFunction WithTopology MetaMathlibExt

example : Nonempty (LeftInvariantMean PUnit) := nonempty_leftInvariantMean_of_commGroup _

-- No enumeration of the group or continuity in the usual real topology is required.
example : Nonempty (LeftInvariantMean (Multiplicative ℝ)) :=
  nonempty_leftInvariantMean_of_commGroup _

-- Translating the alternating sequence on the integers by one negates it.
example : ∃ m : LeftInvariantMean (Multiplicative ℤ),
    m.toPositiveLinearMap (ofNormedAddCommGroupDiscrete
      (fun x => if (ofTopology x).toAdd % 2 = 0 then (1 : ℝ) else -1) 1
      (fun _ => by split <;> simp)) = 0 := by
  obtain ⟨m⟩ := nonempty_leftInvariantMean_of_commGroup (Multiplicative ℤ)
  refine ⟨m, ?_⟩
  apply neg_eq_self.mp
  rw [← map_neg]
  refine Eq.trans (congrArg m.toPositiveLinearMap ?_) (m.invariant (Multiplicative.ofAdd 1) _)
  ext x
  let n := (ofTopology x).toAdd
  change -(if n % 2 = 0 then (1 : ℝ) else -1) = if (-1 + n) % 2 = 0 then 1 else -1
  split_ifs <;> first | rfl | exact neg_neg _ | omega

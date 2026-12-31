/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CrossingZeros

/-! # Tests for uniqueness of a zero from the direction of crossing -/

open Set MathlibExt

-- The zero is an endpoint, and the function has a corner at -1 inside the interval.
example : (Iic (0 : ℝ) ∩ {x | min (-x) 1 = 0}).Subsingleton := by
  refine subsingleton_zeros_of_uniform_derivative_sign _ (fun x => min (-x) 1) ordConnected_Iic
    (continuous_neg.min continuous_const).continuousOn (.inl ?_)
  intro x _ hx
  have hlt : -x < 1 := lt_of_not_ge fun h => one_ne_zero ((min_eq_right h).symm.trans hx)
  refine ⟨-1, (hasDerivAt_neg x).congr_of_eventuallyEq ?_, neg_one_lt_zero⟩
  exact (continuous_neg.continuousAt.eventually_lt_const hlt).mono fun _ h => min_eq_left h.le

-- The positive derivative case also applies on an open interval.
example : (Ioi (-1 : ℝ) ∩ {x | x = 0}).Subsingleton :=
  subsingleton_zeros_of_uniform_derivative_sign _ id ordConnected_Ioi continuousOn_id
    (.inr fun x _ _ => ⟨1, hasDerivAt_id x, zero_lt_one⟩)

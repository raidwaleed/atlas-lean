/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.NewtonRemainder

/-! # Empty, singleton, and repeated Newton nodes -/

open Finset MathlibExt

-- With no nodes the entire kernel is the remainder, even if every unused entry equals t.
example (t z : ℂ) (h : t ≠ z) : 1 / (t - z) = 0 + 1 / ((t - z) * 1) := by
  simpa only [range_zero, sum_empty, prod_empty] using
    (cauchy_kernel_newton_remainder 0 (fun _ ↦ t) t z h (by simp)).1

-- With one node the formula reduces to the difference of two reciprocals.
example (t z a : ℂ) (htz : t ≠ z) (hta : t ≠ a) :
    1 / (t - z) = 1 / (t - a) + (z - a) / ((t - z) * (t - a)) := by
  simpa using (cauchy_kernel_newton_remainder 1 (fun _ ↦ a) t z htz (fun _ _ ↦ hta)).1

-- At a double node the remainder has order exactly two, not just value zero.
example (t a : ℂ) (h : t ≠ a) :
    analyticOrderAt (fun u ↦ (u - a) ^ 2 / ((t - u) * (t - a) ^ 2)) a = 2 := by
  simpa using (cauchy_kernel_newton_remainder 2 (fun _ ↦ a) t a h (fun _ _ ↦ h)).2

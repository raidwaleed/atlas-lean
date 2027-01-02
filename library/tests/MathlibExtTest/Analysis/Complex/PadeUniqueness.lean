/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PadeUniqueness
import Mathlib.Topology.Algebra.Polynomial

/-! # Padé uniqueness for constants and for two different polynomial pairs -/

open Asymptotics Filter MathlibExt Polynomial
open scoped Topology

/-- With both degree bounds zero, the two constant approximants coincide. -/
example (f : ℂ → ℂ) (a b : ℂ) (ha : (fun z => a - f z) =O[𝓝 0] fun z => z)
    (hb : (fun z => b - f z) =O[𝓝 0] fun z => z) : a = b := by
  have h := pade_cross_eq_of_error f 0 0 (C a) 1 (C b) 1 (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simpa using ha) (by simpa using hb)
  simpa using h.1

/-- For `f(z) = 1 - z³`, the pairs `(1, 1)` and `(X + 2, X + 2)` both have error `z³`
near zero. The second denominator is not normalized and vanishes at `-2`. -/
example : (1 : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (X + C 2) /
    algebraMap ℂ[X] (RatFunc ℂ) (X + C 2) := by
  let q : ℂ[X] := X + C 2
  have hq : q.eval 0 ≠ 0 := by simp [q]
  have hd : q.natDegree ≤ 1 := (natDegree_X_add_C _).le
  have he : (fun z => q.eval z / q.eval z - (1 - z ^ 3)) =O[𝓝 0] fun z => z ^ 3 := by
    apply EventuallyEq.isBigO
    filter_upwards [q.continuous.continuousAt.eventually_ne hq] with z hz
    rw [div_self hz, sub_sub_cancel]
  have h := pade_cross_eq_of_error (fun z => 1 - z ^ 3) 1 1 1 1 q q (by simp) hd
    (by simp) hd (by simp) hq (by simpa using isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)) he
  simpa only [map_one, div_one] using h.2

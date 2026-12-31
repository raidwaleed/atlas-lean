/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.Acoustics.IsentropicRiemannInvariants
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests: riemann invariants of plane isentropic flow

## i. Overview

A gas in uniform motion and a characteristic that moves with velocity `u - c`.

## ii. Key results

An example that uses the theorem `riemannInvariant_eq_of_isentropicEuler`.

## iii. Table of contents

- A. A gas in uniform motion

## iv. References

The conventions are those of `PhyslibExt.ClassicalMechanics.Acoustics.IsentropicRiemannInvariants`.
-/

open Set

/-! ## A. A gas in uniform motion -/

/-- A gas with velocity `2`, density `1` and the pressure law `p(ρ) = ρ`, and the characteristic
`X(t) = t` with velocity `2 - 1`. The invariant `u - Q(ρ)` with reference density `1` has the same
value at the points of the characteristic at any two times. -/
example (a b : ℝ) :
    let u : ℝ × ℝ → ℝ := fun _ => 2
    let ρ : ℝ × ℝ → ℝ := fun _ => 1
    let X : ℝ → ℝ := fun t => t
    let Q : ℝ → ℝ := fun r => ∫ s in (1 : ℝ)..r, Real.sqrt (deriv (fun r : ℝ => r) s) / s
    let J : ℝ × ℝ → ℝ := fun z => u z + -1 * Q (ρ z)
    J (X a, a) = J (X b, b) := by
  have hd (r : ℝ) : deriv (fun r : ℝ => r) r = 1 := (hasDerivAt_id r).deriv
  exact WantedExt.Physics.riemannInvariant_eq_of_isentropicEuler univ isOpen_univ (fun _ => 2)
    (fun _ => 1) contDiffOn_const contDiffOn_const (Ioi 0) isOpen_Ioi ordConnected_Ioi
    Subset.rfl (fun _ _ => mem_Ioi.2 one_pos) (fun r => r) contDiffOn_id
    (fun r _ => by rw [hd]; exact one_pos) (fun x t _ => by simp) (fun x t _ => by simp) 1
    (mem_Ioi.2 one_pos) (-1) (Or.inr rfl) univ ordConnected_univ (fun t => t) contDiffOn_id
    (fun _ _ => mem_univ _)
    (fun t _ => (hasDerivAt_id t).hasDerivWithinAt.congr_deriv
      (by simp only [hd, Real.sqrt_one]; norm_num))
    a (mem_univ a) b (mem_univ b)

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ClampedBeam
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Flux equality and one-sided beam derivatives
-/

open Set ClampedBeam

namespace ClampedBeamTest

-- The zero profile is permitted even for a negative parameter.
example : flux 0 1 0 = flux 0 1 1 := by
  have h : solves 0 1 (-1) := ⟨contDiffOn_const, by intro x _; simp⟩
  exact (flux_mono_and_eq_iff 1 (-1) 0 zero_lt_one (neg_lt_zero.mpr zero_lt_one) h
    0 1 le_rfl zero_lt_one le_rfl).2.mpr fun _ _ => rfl

-- The restriction of |x| is affine even though the ambient derivative at zero does not exist.
example : trace abs 1 1 0 = 1 ∧ flux abs 1 0 = flux abs 1 1 := by
  have he : EqOn abs id (Icc (0 : ℝ) 1) := fun _ hx => abs_of_nonneg hx.1
  have h : solves abs 1 0 := by
    refine ⟨contDiffOn_id.congr he, ?_⟩
    intro x hx
    rw [(he.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)).iteratedDeriv_eq 4]
    simp [iteratedDeriv_id]
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  constructor
  · have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    rw [trace, iteratedDerivWithin_congr he h0, iteratedDerivWithin_id h0 hu]
    simp
  · apply (flux_mono_and_eq_iff_of_nonpos le_rfl h le_rfl zero_lt_one le_rfl).2.mpr
    refine Or.inr ⟨rfl, fun x hx => ?_⟩
    rw [trace, iteratedDerivWithin_congr he hx, iteratedDerivWithin_id hx hu]
    simp

-- A nonzero candidate with both clamps cannot have a nonpositive parameter.
example {L a : ℝ} {X : ℝ → ℝ} (hL : 0 < L) (hX : solves X L a) (ha : a ≤ 0)
    (h0 : X 0 = 0) (hd0 : trace X L 1 0 = 0) (hL0 : X L = 0) (hdL : trace X L 1 L = 0) :
    ∀ x ∈ Icc 0 L, X x = 0 := by
  intro x hx
  by_contra hne
  exact ha.not_gt ((positive_of_nonzero_clamped L a X hL hX h0 hd0 hL0 hdL).1 ⟨x, hx, hne⟩)

end ClampedBeamTest

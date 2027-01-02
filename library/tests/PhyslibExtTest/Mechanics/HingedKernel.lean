/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Mechanics.HingedKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The closed-interval `C⁴` formulation follows from the one-sided derivative criterion. -/

open Set HingedKernel

example (r : ℝ) (f : ℝ → ℝ) (hr : r ≤ 0) (hf : ContDiffOn ℝ 4 f (Icc 0 1))
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDerivWithin 4 f (Icc 0 1) x = r * f x)
    (f₀ : f 0 = 0) (f₁ : f 1 = 0) (k₀ : iteratedDerivWithin 2 f (Icc 0 1) 0 = 0)
    (k₁ : iteratedDerivWithin 2 f (Icc 0 1) 1 = 0) : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  let d (i : ℕ) := iteratedDerivWithin i f (Icc 0 1)
  have hd (i : ℕ) (hi : i < 4) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (d i) (d (i + 1) x) (Icc 0 1) x := by
    have h := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
      (n := 4) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))).mp hf
    simpa only [d, iteratedDerivWithin_succ] using (h.2 i hi x hx).hasDerivWithinAt
  refine nonpositive_mode_zero (g := d 1) (k := d 2) (l := d 3) hr ?_ (hd 1 (by decide))
    ?_ ?_ f₀ f₁ k₀ k₁
  · simpa only [d, iteratedDerivWithin_zero] using hd 0 (by decide)
  · intro x hx
    exact (hd 2 (by decide) x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · intro x hx
    rw [← he x hx]
    exact (hd 3 (by decide) x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

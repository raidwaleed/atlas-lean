/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.GlobalIsodepth
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.NormNum

/-!
# Tests for a shared scalar coordinate

* Adjacent unit square interiors on either side of the vertical unit segment admit no common
  continuously differentiable coordinate recovering the first and second coordinates respectively.
* On the two open half-planes separated by the diagonal, the continuous maximum function gives
  the first coordinate where it is larger and the second where it is larger.
-/

open Set Domains.Biology.Omics

example : ¬ ∃ d : ℝ × ℝ → ℝ, ContDiff ℝ 1 d ∧ ∃ h : ℝ → ℝ,
    (∀ z ∈ Ioo (-1 : ℝ) 0 ×ˢ Ioo (0 : ℝ) 1, h (d z) = z.1) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, h (d z) = z.2) := by
  apply no_global_isodepth (isOpen_Ioo.prod isOpen_Ioo)
    ((convex_Ioo _ _).prod (convex_Ioo _ _)) (isOpen_Ioo.prod isOpen_Ioo)
    ((convex_Ioo _ _).prod (convex_Ioo _ _)) (x := (0, 0)) (y := (0, 1))
  all_goals norm_num [closure_prod_eq, closure_Ioo, Set.mem_prod]

example : Continuous (fun z : ℝ × ℝ => max z.1 z.2) ∧
    (∀ z : ℝ × ℝ, z.2 < z.1 → max z.1 z.2 = z.1) ∧
    (∀ z : ℝ × ℝ, z.1 < z.2 → max z.1 z.2 = z.2) :=
  ⟨continuous_fst.max continuous_snd, fun _ h => max_eq_left h.le,
    fun _ h => max_eq_right h.le⟩

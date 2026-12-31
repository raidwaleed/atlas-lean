/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.MeasureTheory.Geometry.SurfaceTests

open MeasureTheory Metric SurfaceTests
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

local notation "E" => EuclideanSpace ℝ (Fin 3)

-- Distinct continuous densities cannot have the same pairing with every test.
example (U : Set E) (hU : IsOpen U) (h : ℝ) (hh : 0 < h) (hS : sphere (0 : E) h ⊆ U)
    (f g : sphere (0 : E) h → ℝ) (hf : Continuous f) (hg : Continuous g)
    (ht : ∀ φ : E → ℝ, IsTestFunctionOn U φ →
      (∫ x, f x * φ x ∂μHE[2]) = ∫ x, g x * φ x ∂μHE[2]) : f = g := by
  let _ := sphere_finite hh
  suffices ∀ x, (f - g) x = 0 from funext fun x => sub_eq_zero.mp (this x)
  apply density_zero_on_sphere U hU h hh hS _ (hf.sub hg)
  intro φ hφ
  have hc : Continuous (fun x : sphere (0 : E) h => φ x) :=
    hφ.1.continuous.comp continuous_subtype_val
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub, ht φ hφ, sub_self]
  · exact (hf.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (hg.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)

-- On the sphere of radius two, some test in the larger open ball detects a negative constant.
example : ∃ φ : E → ℝ, IsTestFunctionOn (ball 0 3) φ ∧
    (∫ x : sphere (0 : E) 2, (-1 : ℝ) * φ x ∂μHE[2]) ≠ 0 := by
  by_contra! ht
  have hs : sphere (0 : E) 2 ⊆ ball 0 3 := by
    intro x hx
    rw [mem_ball, mem_sphere.mp hx]
    norm_num
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 2)).mpr (by norm_num)
  have h := density_zero_on_sphere _ isOpen_ball 2 (by norm_num) hs (fun _ => -1)
    continuous_const ht ⟨x, hx⟩
  norm_num at h

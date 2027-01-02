/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.MomentDeterminants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Matrix

-- For one coordinate only the mixed product needs to be integrable.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (u v : X → ℝ) (hu : Measurable u) (hv : Measurable v)
    (h : Integrable (fun x => u x * v x) μ) :
    let ν := Measure.pi (fun _ : Fin 1 => μ)
    Integrable (fun s => u (s 0) * v (s 0)) ν ∧
      (∫ x, u x * v x ∂μ) = ∫ s, u (s 0) * v (s 0) ∂ν := by
  simpa only [det_fin_one, of_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] using
    integral_of_two_determinants μ 1 le_rfl (fun _ => u) (fun _ => v)
      (fun _ => hu) (fun _ => hv) (fun _ _ => h)

-- Swapping the two indicator functions gives moment determinant -1 and integral -2.
example :
    let f := fun i x : Fin 2 => if i = x then (1 : ℝ) else 0
    let g := fun i x : Fin 2 => if i = x then (0 : ℝ) else 1
    (∫ s : Fin 2 → Fin 2, (Matrix.of fun i j => f i (s j)).det *
      (Matrix.of fun i j => g i (s j)).det ∂Measure.pi (fun _ => Measure.count)) = -2 := by
  intro f g
  have hdet : (Matrix.of fun i j => ∫ x, f i x * g j x ∂Measure.count).det = -1 := by
    norm_num [det_fin_two, integral_count, Fin.sum_univ_two, f, g]
  have h := (integral_of_two_determinants Measure.count 2 (by decide) f g
    (fun _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete)
    (fun _ _ => Integrable.of_finite)).2
  rw [hdet, Nat.factorial_two] at h
  norm_num at h
  linarith

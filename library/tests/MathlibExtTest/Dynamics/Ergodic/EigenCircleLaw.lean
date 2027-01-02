/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.EigenCircleLaw
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Tests for the circle law of eigenfunctions -/

open MeasureTheory EigenCircleLaw

-- Changing the value at the null point does not change the modulus conclusion.
example (f : Lp ℂ 2 (Measure.dirac true)) (hf : ‖f‖ = 1) :
    ∀ᵐ b ∂Measure.dirac true, ‖if b then f b else 0‖ = 1 := by
  have he : Ergodic id (Measure.dirac true) :=
    Ergodic.of_preimage_eq (MeasurePreserving.id _) fun _ _ _ => by
      rw [ae_dirac_eq]
      exact Filter.EventuallyConst.of_tendsto (Filter.tendsto_pure_pure _ _)
  have hu : IsUnitEigen id 1 f := ⟨hf, Filter.Eventually.of_forall fun b => (one_mul (f b)).symm⟩
  have hg : (fun b : Bool => if b then f b else 0) =ᵐ[Measure.dirac true] ⇑f := by
    simp [Filter.EventuallyEq, ae_dirac_eq]
  exact ((unit_modulus_and_ae_versions he hu).2.2 _ hg).1

-- No coordinates are needed to obtain the one-point factor.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : Ergodic T μ) :
    ∃ R : (Empty → Circle) → (Empty → Circle), Ergodic R (μ.map (fun _ => Empty.elim)) := by
  have h := joint_rotation_factor.1 (J := Empty) μ T Empty.elim Empty.elim hT
    (fun j => j.elim)
  obtain ⟨R, -, -, -, -, -, he⟩ := h.2.2.1 (fun j _ => j.elim) (fun j => j.elim)
  exact ⟨R, he⟩

-- For rotation by an irrational angle, the pair law differs from the product of the marginals.
example (m : Measure Circle) [m.IsHaarMeasure] [IsProbabilityMeasure m] :
    m.map (fun z : Circle => (z, z ^ 2)) ≠ m.prod m := by
  obtain ⟨-, -, -, -, -, -, hone, hzero⟩ := joint_rotation_factor.{0, 0}.2 m (Real.sqrt 2)
    irrational_sqrt_two
  intro he
  rw [he, hzero] at hone
  exact zero_ne_one hone

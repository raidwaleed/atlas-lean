/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PositiveHomogeneousUnbiasedEstimator
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Tests for `Domains.Economics.PositiveHomogeneousUnbiasedEstimator`

Covers `homogeneousEstimand_eq_normalShiftMoment` with a concrete positive nonzero $1$-dimensional
normal shift test ($J = 1$, $T(Z, U) = Z_0$, $\dot{\kappa}(h) = h_0$) and a genuine negative
boundary test dropping only positive homogeneity `hhom` ($T \equiv 1$, $\dot{\kappa} \equiv 1$).
-/

namespace DomainsTest.Economics.PositiveHomogeneousUnbiasedEstimator

open MeasureTheory ProbabilityTheory
open WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator
open scoped Matrix unitInterval

private noncomputable def shiftLaw1 (h : EuclideanSpace ℝ (Fin 1)) :
    Measure (EuclideanSpace ℝ (Fin 1) × I) :=
  (multivariateGaussian h (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).prod volume

private lemma integral_coord_shiftLaw1 (h : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) × I => x.1 0) (shiftLaw1 h) ∧
      (∫ x : EuclideanSpace ℝ (Fin 1) × I, x.1 0 ∂shiftLaw1 h) = h 0 := by
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) => z)
      (multivariateGaussian h (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) :=
    IsGaussian.integrable_fun_id
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) => z 0)
      (multivariateGaussian h (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) := by
    let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    exact proj.integrable_comp h1
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) × I => x.1 0) (shiftLaw1 h) :=
    h2.comp_fst volume
  refine ⟨hint, ?_⟩
  rw [shiftLaw1, integral_prod _ hint]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcomm : proj (∫ z, z ∂multivariateGaussian h (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) =
      ∫ z, proj z ∂multivariateGaussian h (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ :=
    (ContinuousLinearMap.integral_comp_comm proj h1).symm
  rw [integral_id_multivariateGaussian] at hcomm
  exact hcomm.symm

/-- Positive nonzero test: for $k = 1$, $J = 1$, $T(Z, U) = Z_0$, $\dot{\kappa}(h) = h_0$,
the theorem yields integrability of $Z_0 \cdot Z$ under $h = 0$ and the identity
$2 = \dot{\kappa}(2) = \langle 2, m \rangle$, forcing $m_0 = 1 \ne 0$. -/
example :
    let m := ∫ x : EuclideanSpace ℝ (Fin 1) × I, x.1 0 • x.1 ∂shiftLaw1 0
    m 0 = 1 := by
  intro m
  have h := homogeneousEstimand_eq_normalShiftMoment
    (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
    (fun h => h 0) (fun x => x.1 0)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_fst).measurable
    (fun γ _ h => by simp)
    (fun h => (integral_coord_shiftLaw1 h).1)
    (fun h => (integral_coord_shiftLaw1 h).2)
  have h1 := h.2 (WithLp.toLp 2 fun _ => (1 : ℝ))
  simp [dotProduct, Matrix.one_mulVec] at h1
  exact h1.symm

/-- Genuine negative boundary test: dropping only `hhom` (taking constant estimator $T \equiv 1$
and constant estimand $\dot{\kappa} \equiv 1$ at $k = 1$, $J = 1$) satisfies measurability,
integrability, and unbiasedness everywhere, yet $m = \mathbb{E}_0[Z] = 0$, so
$\dot{\kappa}(h) = 1 \ne 0 = h^\top J m$. -/
example :
    let m := ∫ x : EuclideanSpace ℝ (Fin 1) × I, (1 : ℝ) • x.1 ∂shiftLaw1 0
    (∀ h : EuclideanSpace ℝ (Fin 1),
      Integrable (fun _ : EuclideanSpace ℝ (Fin 1) × I => (1 : ℝ)) (shiftLaw1 h)) ∧
    (∀ h : EuclideanSpace ℝ (Fin 1),
      (∫ _ : EuclideanSpace ℝ (Fin 1) × I, (1 : ℝ) ∂shiftLaw1 h) = 1) ∧
    (1 : ℝ) ≠ dotProduct (WithLp.toLp 2 fun _ => (1 : ℝ))
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ m) := by
  intro m
  refine ⟨fun _ => by unfold shiftLaw1; exact integrable_const _,
    fun _ => by simp [shiftLaw1, Measure.real], ?_⟩
  have hm0 : m 0 = 0 := by
    have h0 := (integral_coord_shiftLaw1 0).2
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) × I => x.1) (shiftLaw1 0) :=
      IsGaussian.integrable_fun_id.comp_fst volume
    let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hcomm : proj m = ∫ x, proj ((1 : ℝ) • x.1) ∂shiftLaw1 0 :=
      (ContinuousLinearMap.integral_comp_comm proj (by simpa using h1)).symm
    have hcomm' : m 0 = ∫ x : EuclideanSpace ℝ (Fin 1) × I, x.1 0 ∂shiftLaw1 0 := by
      simpa [proj, one_smul] using hcomm
    simpa using hcomm'.trans h0
  simp [dotProduct, Matrix.one_mulVec, hm0]

end DomainsTest.Economics.PositiveHomogeneousUnbiasedEstimator

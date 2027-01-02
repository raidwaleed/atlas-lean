/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.ShortTime.Clip
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/- The Gaussian law of the noise at a density and a mode, and its distance to the law at another
density. -/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open scoped NNReal ENNReal RealInnerProductSpace

variable {n m : ℕ} {d : EcologicalCoefficients n m}

/- The vector with entries `cᵢ (Γᵀ e)ᵢ`. -/
noncomputable def noise (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => c i * ∑ j, Γ j i * e j

private theorem continuous_noise (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    Continuous (noise Γ c) := by
  unfold noise
  fun_prop

/- A linear form of a standard Gaussian vector has the variance of its coefficients. -/
private theorem integral_linear_sq (w : Fin n → ℝ) :
    Integrable (fun e : EuclideanSpace ℝ (Fin n) => (∑ j, w j * e j) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
    ∫ e : EuclideanSpace ℝ (Fin n), (∑ j, w j * e j) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = ∑ j, w j ^ 2 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ (WithLp.toLp 2 w)
  have hL (e : EuclideanSpace ℝ (Fin n)) : L e = ∑ j, w j * e j := by
    simp [L, PiLp.inner_apply, mul_comm]
  have h₁ := variance_dual_stdGaussian L
  rw [variance_of_integral_eq_zero L.continuous.aemeasurable (integral_strongDual_stdGaussian L),
    innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] at h₁
  have h₂ := (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin n))) L 2
    (by simp)).integrable_sq
  simp only [hL] at h₁ h₂
  exact ⟨h₂, h₁⟩

/- Mean square of the noise vector. -/
private theorem lintegral_noise_sq (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    ∫⁻ e, ‖noise Γ c e‖ₑ ^ (2 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ENNReal.ofReal (∑ i, c i ^ 2 * (Γ.transpose * Γ) i i) := by
  have h₁ (e : EuclideanSpace ℝ (Fin n)) : ‖noise Γ c e‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∑ i, c i ^ 2 * (∑ j, Γ j i * e j) ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    simp [EuclideanSpace.real_norm_sq_eq, noise, mul_pow]
  have h₂ (i : Fin n) := integral_linear_sq fun j => Γ j i
  simp only [h₁]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun i _ => (h₂ i).1.const_mul _)
    (ae_of_all _ fun e => Finset.sum_nonneg fun i _ => by positivity),
    integral_finsetSum _ fun i _ => (h₂ i).1.const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (h₂ i).2, Matrix.mul_apply]
  simp [pow_two]

/- The law of the noise vector. -/
noncomputable def gauss (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨(stdGaussian (EuclideanSpace ℝ (Fin n))).map (noise Γ c), inferInstance⟩

theorem charFun_gauss (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    charFun (gauss Γ c : Measure (EuclideanSpace ℝ (Fin n))) ξ =
      Real.exp (-((∑ j, (∑ i, Γ j i * (c i * ξ i)) ^ 2) / 2)) := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => ∑ i, Γ j i * (c i * ξ i)
  have h₁ (e : EuclideanSpace ℝ (Fin n)) : ⟪noise Γ c e, ξ⟫ = ⟪e, w⟫ := by
    simp only [noise, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ := charFun_stdGaussian w
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, charFun_apply] at h₂
  rw [charFun_apply]
  change ∫ x, _ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).map (noise Γ c) = _
  rw [integral_map (continuous_noise Γ c).aemeasurable (by fun_prop)]
  simp only [h₁, h₂, w]
  push_cast
  congr 1
  ring

theorem lintegral_gauss (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    ∫⁻ u, edist 0 u ^ (2 : ℝ) ∂(gauss Γ c : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (∑ i, c i ^ 2 * (Γ.transpose * Γ) i i) := by
  change ∫⁻ u, _ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).map (noise Γ c) = _
  rw [lintegral_map (by fun_prop) (continuous_noise Γ c).measurable, ← lintegral_noise_sq]
  simp only [edist_comm (0 : EuclideanSpace ℝ (Fin n)), edist_zero_right]

/- The same Gaussian vector couples the noise laws of two densities. -/
theorem wasserstein_gauss (Γ : Matrix (Fin n) (Fin n) ℝ) (c c' : Fin n → ℝ) :
    wasserstein 2 (gauss Γ c) (gauss Γ c') ≤
      ENNReal.ofReal √(∑ i, (c i - c' i) ^ 2 * (Γ.transpose * Γ) i i) := by
  let F (e : EuclideanSpace ℝ (Fin n)) := (noise Γ c e, noise Γ c' e)
  have hF : Measurable F :=
    (continuous_noise Γ c).measurable.prodMk (continuous_noise Γ c').measurable
  let π : ProbabilityMeasure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    ⟨(stdGaussian (EuclideanSpace ℝ (Fin n))).map F, inferInstance⟩
  have hπ : IsCoupling (gauss Γ c) (gauss Γ c') π := by
    constructor
    · change (stdGaussian _).map (noise Γ c) = ((stdGaussian _).map F).map Prod.fst
      rw [Measure.map_map measurable_fst hF]
      rfl
    · change (stdGaussian _).map (noise Γ c') = ((stdGaussian _).map F).map Prod.snd
      rw [Measure.map_map measurable_snd hF]
      rfl
  refine (wasserstein_le_of_isCoupling zero_le_two hπ).trans ?_
  change (∫⁻ z, _ ∂(stdGaussian _).map F) ^ _ ≤ _
  rw [lintegral_map (by fun_prop) hF]
  have h₁ (e : EuclideanSpace ℝ (Fin n)) : edist (F e).1 (F e).2 = ‖noise Γ (c - c') e‖ₑ := by
    rw [eDist_eq_eNorm_sub]
    congr 1
    ext i
    simp [F, noise, sub_mul]
  simp only [h₁, lintegral_noise_sq, Pi.sub_apply]
  rw [ENNReal.ofReal_rpow_of_nonneg _ (by norm_num), Real.sqrt_eq_rpow]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

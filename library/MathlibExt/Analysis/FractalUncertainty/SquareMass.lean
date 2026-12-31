/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# Square mass and translated pairings

Work with integrals of representatives. In particular the mass in a translated ball can
be estimated by pairing with a fixed test on a ball about zero.
-/

open MeasureTheory Metric Real
open scoped ComplexConjugate ComplexInnerProductSpace

namespace FractalUncertainty

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

/-- The square mass of a complex function with respect to `μ`. -/
@[expose] public noncomputable def mass (μ : Measure X) (f : X → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂μ

/-- Square mass is nonnegative. -/
public lemma mass_nonneg (μ : Measure X) (f : X → ℂ) : 0 ≤ mass μ f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The pairing of a function with itself is the complex cast of its mass. -/
public lemma pairing_self (μ : Measure X) (f : X → ℂ) :
    (∫ x, conj (f x) * f x ∂μ) = (mass μ f : ℂ) := by
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, mass]

/-- Representatives of two `L²` classes compute the Hilbert space pairing. -/
public lemma pairing_toLp (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

/-- The ordinary squared norm is the mass of a square-integrable representative. -/
public lemma norm_toLp_sq (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = mass μ f := by
  rw [← @inner_self_eq_norm_sq ℂ, pairing_toLp, pairing_self]
  exact Complex.ofReal_re _

/-- The mass of an `L²` class is its squared norm. -/
public lemma mass_Lp (f : Lp ℂ 2 μ) : mass μ f = ‖f‖ ^ 2 := by
  rw [← norm_toLp_sq (Lp.memLp f), Lp.toLp_coeFn]

/-- Cauchy--Schwarz for the integral pairing of two square-integrable functions. -/
public lemma norm_pairing_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, conj (f x) * g x ∂μ‖ ≤ √(mass μ f) * √(mass μ g) := by
  rw [← pairing_toLp hf hg, ← norm_toLp_sq hf, ← norm_toLp_sq hg,
    sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integrate a density in a ball of radius `r` centered at `x`. -/
@[expose] public noncomputable def ballTotal (μ : Measure E) (r : ℝ) (F : E → ℝ) (x : E) : ℝ :=
  ∫ y in closedBall x r, F y ∂μ

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- Translate a ball integral to the ball at the origin. -/
public lemma ballTotal_eq (r : ℝ) (F : E → ℝ) (x : E) :
    ballTotal μ r F x = ∫ y in closedBall (0 : E) r, F (x + y) ∂μ := by
  have he := (measurePreserving_add_left μ x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding F (closedBall x r)
  simpa only [ballTotal, preimage_add_left_closedBall, neg_add_cancel] using he.symm

/-- Continuous functions restricted to a closed ball in finite dimension are in `L²`. -/
public lemma memLp_ball {f : E → ℂ} (hf : Continuous f) (x : E) (r : ℝ) :
    MemLp f 2 (μ.restrict (closedBall x r)) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- For two continuous functions, their pairing after translation by different vectors
on a closed ball is bounded by the geometric mean of their masses on the translated balls. -/
public lemma ball_pairing_le {f g : E → ℂ} (hf : Continuous f) (hg : Continuous g)
    (r : ℝ) (x y : E) :
    ‖∫ z in closedBall (0 : E) r, conj (f (x + z)) * g (y + z) ∂μ‖ ≤
      √(ballTotal μ r (fun z ↦ ‖f z‖ ^ 2) x) * √(ballTotal μ r (fun z ↦ ‖g z‖ ^ 2) y) := by
  rw [ballTotal_eq, ballTotal_eq]
  exact norm_pairing_le (memLp_ball (hf.comp (continuous_const.add continuous_id)) _ _)
    (memLp_ball (hg.comp (continuous_const.add continuous_id)) _ _)

open scoped Convolution in
/-- Integrating the mass over all centers counts every point with multiplicity the volume
of a single ball. No regularity of the integrable density is needed. -/
public theorem integral_ballTotal {F : E → ℝ} (hF : Integrable F μ) (r : ℝ) :
    Integrable (ballTotal μ r F) μ ∧
      (∫ x, ballTotal μ r F x ∂μ) = μ.real (closedBall (0 : E) r) * ∫ x, F x ∂μ := by
  let b := (closedBall (0 : E) r).indicator (fun _ ↦ (1 : ℝ))
  have hb : Integrable b μ := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have he : ballTotal μ r F = F ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] b := by
    funext x
    rw [ballTotal, ← integral_indicator measurableSet_closedBall, convolution_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hiff : x - y ∈ closedBall (0 : E) r ↔ y ∈ closedBall x r := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm, mem_closedBall]
    by_cases h : y ∈ closedBall x r
    · simp [b, h, hiff.mpr h]
    simp [b, h, mt hiff.mp h]
  rw [he, integral_convolution _ hF hb]
  refine ⟨hF.integrable_convolution _ hb, ?_⟩
  simp [b, integral_indicator measurableSet_closedBall, mul_comm]

end FractalUncertainty

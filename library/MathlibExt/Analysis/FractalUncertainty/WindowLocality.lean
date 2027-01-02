/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.Spectrum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
# Locality of translated Fourier windows

Compute a window value by pairing with a modulated translate of its inverse transform.
The pairing works for arbitrary square-integrable inputs, including sharp restrictions
of a band-limited function.
-/

open MeasureTheory FourierTransform Real Filter Set
open scoped RealInnerProductSpace ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m F g : E → ℂ}

local notation "L²" => Lp ℂ 2 (volume : Measure E)

private lemma window_pairing {T : E → ℂ} (ht : Integrable T) (ht' : MemLp T 2)
    (hF : MemLp F 2) (hg : g =ᵐ[volume] (𝓕⁻ (hF.toLp F) : L²)) :
    (∫ ξ, conj (T ξ) * F ξ) = ∫ y, conj (𝓕⁻ T y) * g y := by
  rw [← pairing_toLp ht' hF, ← (Lp.fourierTransformₗᵢ E ℂ).symm.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [inverse_ae ht ht', hg] with y hy hy'
  rw [hy, hy', RCLike.inner_apply, mul_comm]
  rfl

private lemma window_value (hm : Continuous m) (hi : Integrable m) (hm' : MemLp m 2)
    (hF : MemLp F 2) (hg : g =ᵐ[volume] (𝓕⁻ (hF.toLp F) : L²)) (a x : E) :
    𝓕⁻ (fun ξ ↦ m ξ * F (ξ + a)) x =
      ∫ y, conj (Complex.exp (↑(2 * π * ⟪a, y⟫) * Complex.I) * conj (𝓕⁻ m (x - y))) * g y := by
  let T := fun ξ : E ↦ conj (Complex.exp (↑(2 * π * ⟪ξ - a, x⟫) * Complex.I) * m (ξ - a))
  have hc : Continuous T := by unfold T; fun_prop
  have hn (ξ : E) : ‖T ξ‖ = ‖m (ξ - a)‖ := by
    unfold T
    rw [Complex.norm_conj, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have ht : Integrable T := (hi.comp_sub_right a).norm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ (hn ξ).le)
  have ht' : MemLp T 2 :=
    (hm'.comp_measurePreserving (measurePreserving_sub_right volume a)).norm.mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ (hn ξ).le)
  have he (y : E) : 𝓕⁻ T y =
      Complex.exp (↑(2 * π * ⟪a, y⟫) * Complex.I) * conj (𝓕⁻ m (x - y)) := by
    rw [fourierInv_eq', fourierInv_eq', ← integral_conj, ← integral_const_mul,
      ← integral_add_right_eq_self _ a]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [T, add_sub_cancel_right, smul_eq_mul, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, inner_add_left, inner_sub_right, ← mul_assoc,
      ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [← he]
  rw [← window_pairing ht ht' hF hg, fourierInv_eq']
  conv_rhs => rw [← integral_add_right_eq_self _ a]
  simp only [T, add_sub_cancel_right, starRingEnd_self_apply, smul_eq_mul, mul_assoc]

/-- If the inverse transform of a continuous `L¹ ∩ L²` multiplier vanishes outside the
closed ball of radius `r`, a translated window at `x` depends only on values within `r`
of `x`. Here `g` and `h` represent the inverse `L²` transforms of `F` and `G`, and agree
on that ball. No spectral support condition is imposed. -/
public theorem local_window {G h : E → ℂ} (hm : Continuous m) (hi : Integrable m)
    (hm' : MemLp m 2) {r : ℝ} (hs : ∀ z, r < ‖z‖ → 𝓕⁻ m z = 0)
    (hF : MemLp F 2) (hG : MemLp G 2) (hg : g =ᵐ[volume] (𝓕⁻ (hF.toLp F) : L²))
    (hh : h =ᵐ[volume] (𝓕⁻ (hG.toLp G) : L²)) (a x : E)
    (he : ∀ y, dist x y ≤ r → g y = h y) :
    𝓕⁻ (fun ξ ↦ m ξ * F (ξ + a)) x = 𝓕⁻ (fun ξ ↦ m ξ * G (ξ + a)) x := by
  rw [window_value hm hi hm' hF hg, window_value hm hi hm' hG hh]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  rcases le_or_gt (dist x y) r with hy | hy
  · simp only [he y hy]
  rw [dist_eq_norm] at hy
  simp [hs _ hy]

end FractalUncertainty

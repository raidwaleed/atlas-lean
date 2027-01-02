/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.TwistedSolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the exponential density

Use opposite exponentials on the cutoff and on the translated bump test. This gives
the untwisted Cauchy--Riemann equations for each smoothing of the corrected cutoff.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : E × E → ℝ} {f : E × E → ℂ}

private lemma untwist (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f) (d : ℝ) (c : ℂ)
    (v : E) (z : E × E) :
    twisted Φ (-(d : ℂ)) c v (fun x ↦ f x * Real.exp (d * Φ x)) z =
      partialPair c v f z * Real.exp (d * Φ z) := by
  have he : ContDiff ℝ ∞ (fun x ↦ Real.exp (d * Φ x)) := (contDiff_const.mul hΦ).exp
  have hd := (((hΦ.differentiable (by simp) z).hasFDerivAt.const_mul d).exp).fderiv
  have he' : ContDiff ℝ ∞ (fun x ↦ (Real.exp (d * Φ x) : ℂ)) := ofRealCLM.contDiff.comp he
  rw [twisted, partialPair_mul hf he', partialPair_real he,
    partialPair_real hΦ, hd]
  simp only [smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma all_directions {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (z : E × E) (h : ∀ i, partialPair I (e i) f z = 0) (v : E) : partialPair I v f z = 0 := by
  let L := fderiv ℝ f z
  let T : E →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ L (w, 0) + I * L (0, w)
      map_add' := by
        intro x y
        rw [show (x + y, (0 : E)) = (x, 0) + (y, 0) by simp,
          show ((0 : E), x + y) = (0, x) + (0, y) by simp, map_add, map_add]
        ring
      map_smul' := by
        intro r x
        rw [show (r • x, (0 : E)) = r • (x, 0) by simp,
          show ((0 : E), r • x) = r • (0, x) by simp, map_smul, map_smul]
        simp only [RingHom.id_apply, real_smul]
        ring }
  have ht (i) : T (e i) = 0 := h i
  change T v = 0
  rw [← e.sum_repr v, map_sum]
  simp only [map_smul, ht, smul_zero, Finset.sum_const_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (E × E)} [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι]

private lemma mean_equation (k : ContDiffBump (0 : E × E)) (hf : LocallyIntegrable f μ)
    (v : E) (z : E × E)
    (h : (∫ y, conj (partialPair (-I) v (bumpTest μ k z) y) * f y ∂μ) = 0) :
    partialPair I v (localMean μ k f) z = 0 := by
  have hc : ContDiff ℝ ∞ (fun _ : E × E ↦ (0 : ℝ)) := contDiff_const
  have he := twisted_localMean_error k hc hf 0 I v z (ε := 0) (by simp [coefficient])
  simpa only [twisted, conj_I, map_zero, neg_zero, zero_mul, add_zero, h, norm_le_zero_iff]
    using he

/-- Let `Φ` be smooth with trace at least `4 * radiusSq v / (1 + radiusSq z)^2`.
For any scalar test `f` and orthonormal basis `e`, there is a square-integrable correction
`u` with mass at most twice the sum of the squared norms of the untwisted partials of `f`
weighted by `(1 + radiusSq) exp(-Φ/2)`. Every normalized bump smoothing of
`f - u exp(Φ/2)` satisfies all the Cauchy--Riemann equations. -/
public theorem exists_corrected_test (μ : Measure (E × E)) [μ.IsAddHaarMeasure]
    (hΦ : ContDiff ℝ ∞ Φ) (hl : ∀ z v, 4 * radiusSq v / (1 + radiusSq z) ^ 2 ≤ tracePair Φ z v)
    (e : OrthonormalBasis ι ℝ E) (hf : IsTest f) :
    ∃ u : E × E → ℂ, MemLp u 2 μ ∧
      mass μ u ≤ 2 * ∑ i, mass μ (fun z ↦ ((1 + radiusSq z : ℝ) : ℂ) *
        (partialPair I (e i) f z * Real.exp (-1 / 2 * Φ z))) ∧
      ∀ k : ContDiffBump (0 : E × E), ∀ z v, partialPair I v
        (localMean μ k (fun x ↦ f x - u x * Real.exp (1 / 2 * Φ x))) z = 0 := by
  let w := fun (d : ℝ) x ↦ (Real.exp (d * Φ x) : ℂ)
  have hw (d) : ContDiff ℝ ∞ (w d) := ofRealCLM.contDiff.comp (contDiff_const.mul hΦ).exp
  obtain ⟨u, hu, hb, he⟩ := exists_twisted_solution μ hΦ hl e (hf.mul (hw (-1 / 2)))
  refine ⟨u, hu, ?_, ?_⟩
  · have h (i : ι) (z) : forward Φ (e i) (fun x ↦ f x * w (-1 / 2) x) z =
        partialPair I (e i) f z * w (-1 / 2) z := by
      simpa only [forward, ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat, neg_div, neg_neg]
        using untwist hΦ hf.1 (-1 / 2) I (e i) z
    simp_rw [h] at hb
    exact hb
  intro k z v
  refine all_directions e z (fun i ↦ ?_) v
  have hi := (hf.integrable (μ := μ)).locallyIntegrable.sub
    ((hu.locallyIntegrable (by norm_num)).mul_continuous (hw (1 / 2)).continuous)
  apply mean_equation k hi
  have ht := isTest_bumpTest (μ := μ) k z
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    (he _ (ht.mul (hw (1 / 2))) i)
  have ha : backward Φ (e i) (fun x ↦ bumpTest μ k z x * w (1 / 2) x) y =
      partialPair (-I) (e i) (bumpTest μ k z) y * w (1 / 2) y := by
    simpa only [backward, ofReal_div, ofReal_one, ofReal_ofNat, neg_div]
      using untwist hΦ ht.1 (1 / 2) (-I) (e i) y
  have hm : w (1 / 2) y * w (-1 / 2) y = 1 := by
    unfold w
    rw [← ofReal_mul, ← Real.exp_add, show 1 / 2 * Φ y + -1 / 2 * Φ y = 0 by ring,
      Real.exp_zero, ofReal_one]
  simp only [ha, map_mul, Pi.sub_apply, show conj (w (1 / 2) y) = w (1 / 2) y from conj_ofReal _]
  linear_combination -(conj (partialPair (-I) (e i) (bumpTest μ k z) y) * f y) * hm

end FractalUncertainty

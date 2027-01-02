/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.WeakEnergy
import MathlibExt.Analysis.FractalUncertainty.WeakProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solving the twisted equation with a norm estimate

Use reciprocal weights in the pairing with the weakly closed form. The energy estimate
controls one factor. The other depends only on the prescribed smooth test.
-/

open MeasureTheory Real Filter
open scoped ContDiff ComplexConjugate ComplexInnerProductSpace

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] {μ : Measure (E × E)}
  [μ.IsAddHaarMeasure] {Φ : E × E → ℝ} {e : OrthonormalBasis ι ℝ E}
  {q : ι → E × E → ℂ} {g f : E × E → ℂ}

private lemma weighted_pairing {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u v : ι → X → ℂ} (hu : ∀ i, MemLp (u i) 2 ν) (hv : ∀ i, MemLp (v i) 2 ν) :
    ‖∑ i, ∫ z, conj (u i z) * v i z ∂ν‖ ^ 2 ≤
      (∑ i, mass ν (u i)) * ∑ i, mass ν (v i) := by
  have h : ‖∑ i, ∫ z, conj (u i z) * v i z ∂ν‖ ≤
      ∑ i, √(mass ν (u i)) * √(mass ν (v i)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_pairing_le (hu i) (hv i))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [sq_sqrt (mass_nonneg _ _)] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ √(mass ν (u i))) (fun i ↦ √(mass ν (v i)))

private lemma pairing_estimate (h : WeakSystem μ Φ e q g) (hΦ : ContDiff ℝ ∞ Φ)
    (hl : ∀ z v, 4 * radiusSq v / (1 + radiusSq z) ^ 2 ≤ tracePair Φ z v) (hf : IsTest f) :
    ‖∫ z, conj (f z) * g z ∂μ‖ ^ 2 ≤
      (2 * ∑ i, mass μ (fun z ↦ ((1 + radiusSq z : ℝ) : ℂ) * forward Φ (e i) f z)) *
        mass μ g := by
  let R := fun z : E × E ↦ 1 + radiusSq z
  have hR (z) : 1 ≤ R z := le_add_of_nonneg_right (radiusSq_nonneg z)
  have hp (z) : 0 < R z := zero_lt_one.trans_le (hR z)
  have hc : Continuous R := continuous_const.add smooth_radiusSq.continuous
  let u := fun i z ↦ (R z : ℂ) * forward Φ (e i) f z
  let v := fun i z ↦ (R z : ℂ)⁻¹ * q i z
  have hu (i) : MemLp (u i) 2 μ := by
    have ht := hf.fwd hΦ (e i)
    have hcont : Continuous (u i) := (Complex.continuous_ofReal.comp hc).mul ht.1.continuous
    exact hcont.memLp_of_hasCompactSupport (ht.2.mul_left (f := fun z ↦ (R z : ℂ)))
  have hv (i) : MemLp (v i) 2 μ := by
    have hi : Continuous fun z ↦ (R z : ℂ)⁻¹ :=
      (Complex.continuous_ofReal.comp hc).inv₀ fun z ↦ Complex.ofReal_ne_zero.mpr (hp z).ne'
    refine (h.vec i).of_le_mul (c := 1)
      (hi.aestronglyMeasurable.mul (h.vec i).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
    unfold v
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hp z).le]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hR z)) (norm_nonneg _)
  have hq : ∑ i, mass μ (v i) ≤ 2 * mass μ g := by
    have hle := h.energy hΦ ((hc.inv₀ (fun z ↦ (hp z).ne')).pow 2) (fun _ ↦ sq_nonneg _)
      (fun z ↦ pow_le_one₀ (inv_nonneg.mpr (hp z).le) (inv_le_one_of_one_le₀ (hR z)))
    have htr (z w : E × E) : (R z)⁻¹ ^ 2 * radiusSq w ≤ tracePair Φ z w := by
      refine le_trans ?_ (hl z w)
      rw [inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by linarith [radiusSq_nonneg w]) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (hle htr)
    unfold mass
    rw [← integral_finsetSum _ (fun i _ ↦ (hv i).norm.integrable_sq)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [v, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hp z).le,
      mul_pow, Finset.mul_sum, Pi.pow_apply, Pi.inv_apply]
  have he : (∑ i, ∫ z, conj (u i z) * v i z ∂μ) = -(∫ z, conj (f z) * g z ∂μ) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h.div f hf)
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hn : (R z : ℂ) ≠ 0 := by exact_mod_cast (hp z).ne'
    simp only [u, v, map_mul, Complex.conj_ofReal]
    field_simp
  have hb := weighted_pairing hu hv
  rw [he, norm_neg] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hq (Finset.sum_nonneg fun i _ ↦
    mass_nonneg μ (u i))).trans_eq (by change _ = (2 * ∑ i, mass μ (u i)) * mass μ g; ring))

private lemma pairing_class {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {u : Lp ℂ 2 ν} {w : Y → ℂ} (hf : MemLp w 2 ν) :
    ⟪hf.toLp w, u⟫ = ∫ z, conj (w z) * u z ∂ν := by
  simpa only [Lp.toLp_coeFn] using pairing_toLp hf (Lp.memLp u)

/-- Given an orthonormal basis, a smooth real potential with trace at least
`4 * radiusSq v / (1 + radiusSq z)^2`, and a smooth compactly supported scalar test `f`,
there is an `L²` correction `u` with square mass at most twice the sum of the square masses
of the twisted derivatives of `f` multiplied by `1 + radiusSq`. The remainder `f-u` pairs
to zero with every backward derivative of a scalar test, for the given additive Haar measure. -/
public theorem exists_twisted_solution (μ : Measure (E × E)) [μ.IsAddHaarMeasure]
    (hΦ : ContDiff ℝ ∞ Φ) (hl : ∀ z v, 4 * radiusSq v / (1 + radiusSq z) ^ 2 ≤ tracePair Φ z v)
    (e : OrthonormalBasis ι ℝ E) (hf : IsTest f) :
    ∃ u : E × E → ℂ, MemLp u 2 μ ∧
      mass μ u ≤ 2 * ∑ i, mass μ (fun z ↦ ((1 + radiusSq z : ℝ) : ℂ) * forward Φ (e i) f z) ∧
      ∀ w, IsTest w → ∀ i, (∫ z, conj (backward Φ (e i) w z) * (f z - u z) ∂μ) = 0 := by
  let S := {w : E × E → ℂ // IsTest w}
  let X : S → Lp ℂ 2 μ := fun w ↦ w.2.memLp.toLp w.1
  let T : S → ι → Lp ℂ 2 μ := fun w i ↦ (w.2.fwd hΦ (e i)).memLp.toLp _
  let A : S → ι → Lp ℂ 2 μ := fun w i ↦ (w.2.bwd hΦ (e i)).memLp.toLp _
  have hc (w v : S) (i j : ι) : ⟪A w i, T v j⟫ = ⟪A w j, T v i⟫ := by
    unfold A T
    rw [pairing_toLp, pairing_toLp, ← neg_inj, ← integral_forward hΦ w.2 (v.2.fwd hΦ (e j)),
      ← integral_forward hΦ w.2 (v.2.fwd hΦ (e i))]
    simp_rw [forward_comm hΦ v.2.1 (e i) (e j)]
  have had (w v : S) (i : ι) : ⟪T w i, X v⟫ = -⟪X w, A v i⟫ := by
    unfold T X A
    rw [pairing_toLp, pairing_toLp, integral_backward hΦ w.2 v.2, neg_neg]
  let B := 2 * ∑ i, mass μ (fun z ↦ ((1 + radiusSq z : ℝ) : ℂ) * forward Φ (e i) f z)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mass_nonneg _ _)
  obtain ⟨u, hu, he⟩ := exists_weak_correction hc had (X ⟨f, hf⟩) hB (by
    intro g q hq hd
    have hw : WeakSystem μ Φ e (fun i ↦ q i) g := by
      refine ⟨fun i ↦ Lp.memLp (q i), Lp.memLp g, ?_, ?_⟩
      · intro w hw
        simpa only [T, X, pairing_class] using hd ⟨w, hw⟩
      intro w hw i j
      simpa only [A, pairing_class] using hq ⟨w, hw⟩ i j
    rw [show X ⟨f, hf⟩ = (hf.memLp (μ := μ)).toLp f from rfl, pairing_class, ← mass_Lp]
    exact pairing_estimate hw hΦ hl hf)
  refine ⟨u, Lp.memLp u, (mass_Lp u).trans_le hu, ?_⟩
  intro w hw i
  have h := he ⟨w, hw⟩ i
  unfold A at h
  rw [pairing_class] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_sub (X ⟨f, hf⟩) u, (hf.memLp (μ := μ)).coeFn_toLp] with z hz hz'
  simp only [hz, Pi.sub_apply, X, hz']

end FractalUncertainty

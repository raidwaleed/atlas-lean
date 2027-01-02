/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.HalfDensity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correcting a fixed cutoff uniformly in the potential

The derivatives of the cutoff vanish off a fixed annulus. On that annulus a bound on
the inverse density suffices to control the mass of the correction.
-/

open MeasureTheory Complex Metric Set Filter Topology
open scoped ContDiff Convolution

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (E × E)} [μ.IsAddHaarMeasure]
  {ι : Type} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma cutoff_test (b : ContDiffBump (0 : E × E)) : IsTest (fun z ↦ (b z : ℂ)) :=
  ⟨ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left (g := Complex.ofReal)
    Complex.ofReal_zero⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma cutoff_partial (b : ContDiffBump (0 : E × E)) (v : E) (z : E × E)
    (h : partialPair I v (fun x ↦ (b x : ℂ)) z ≠ 0) : b.rIn ≤ ‖z‖ ∧ ‖z‖ ≤ b.rOut := by
  have hd : fderiv ℝ b z ≠ 0 := by
    intro he
    simp [partialPair_real b.contDiff, he] at h
  constructor
  · by_contra! ht
    have hg := b.eventuallyEq_one_of_mem_ball (x := z) (by simpa using ht)
    apply hd
    rw [hg.fderiv_eq]
    exact fderiv_const_apply ..
  have hm : z ∈ tsupport b := by
    by_contra hz
    exact hd (fderiv_of_notMem_tsupport ℝ hz)
  rwa [b.tsupport_eq, mem_closedBall, dist_zero_right] at hm

private lemma mean_cutoff (b k : ContDiffBump (0 : E × E)) (x : E × E) :
    ‖localMean μ k (fun y ↦ (b y : ℂ)) x‖ ≤ 1 := by
  rw [localMean_eq]
  have hi := (k.integrable_normed (μ := μ)).comp_sub_left x
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [norm_smul, norm_real, Real.norm_of_nonneg (k.nonneg_normed _),
      Real.norm_of_nonneg b.nonneg]
    exact mul_le_of_le_one_right (k.nonneg_normed _) b.le_one
  rw [integral_sub_left_eq_self, k.integral_normed]

/-- Fix a Haar measure, an orthonormal basis and a bound `M`. There are a smooth compact
test and a common nonnegative bound on the square mass of its corrections for all smooth
potentials with the displayed strict trace bound and `exp(-Φ/2) ≤ M` on `1 ≤ ‖z‖ ≤ 2`.
For each normalized bump of outer radius at most one, the smoothed test is one at zero,
has modulus at most one and vanishes beyond radius three. The corrected smoothings satisfy
the Cauchy--Riemann equations in every direction. -/
public theorem exists_cutoff_correction (μ : Measure (E × E)) [μ.IsAddHaarMeasure]
    (e : OrthonormalBasis ι ℝ E) (M : ℝ) :
    ∃ (χ : E × E → ℂ) (B : ℝ), IsTest χ ∧ 0 ≤ B ∧
      (∀ k : ContDiffBump (0 : E × E), k.rOut ≤ 1 → localMean μ k χ 0 = 1 ∧
        (∀ z, ‖localMean μ k χ z‖ ≤ 1) ∧ ∀ z, 3 < ‖z‖ → localMean μ k χ z = 0) ∧
      ∀ Φ : E × E → ℝ, ContDiff ℝ ∞ Φ →
      (∀ z v, 4 * radiusSq v / (1 + radiusSq z) ^ 2 ≤ tracePair Φ z v) →
      (∀ z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → Real.exp (-1 / 2 * Φ z) ≤ M) →
      ∃ u : E × E → ℂ, MemLp u 2 μ ∧ mass μ u ≤ B ∧
        ∀ k : ContDiffBump (0 : E × E), ∀ z v, partialPair I v
          (localMean μ k (fun x ↦ χ x - u x * Real.exp (1 / 2 * Φ x))) z = 0 := by
  let b : ContDiffBump (0 : E × E) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ := fun z ↦ (b z : ℂ)
  have hχ : IsTest χ := cutoff_test b
  let g := fun i z ↦ ((1 + radiusSq z : ℝ) : ℂ) * partialPair I (e i) χ z
  have hg (i) : IsTest (g i) := by
    have hr : ContDiff ℝ ∞ (fun z : E × E ↦ ((1 + radiusSq z : ℝ) : ℂ)) :=
      ofRealCLM.contDiff.comp (contDiff_const.add smooth_radiusSq)
    exact ⟨hr.mul (smooth_partialPair hχ.1 _ _), (compact_partialPair hχ.2 _ _).mul_left
      (f := fun z ↦ ((1 + radiusSq z : ℝ) : ℂ))⟩
  refine ⟨χ, 2 * ∑ i, mass μ (g i) * M ^ 2, hχ, mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mass_nonneg _ _) (sq_nonneg _)), ?_, ?_⟩
  · intro k hk
    have h0 : χ 0 = 1 := by
      simp only [χ, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), ofReal_one]
    refine ⟨Eq.trans ?_ h0, mean_cutoff b k, ?_⟩
    · apply ContDiffBump.normed_convolution_eq_right
      intro y hy
      rw [h0, show χ y = (b y : ℂ) from rfl, b.one_of_mem_closedBall
        (mem_closedBall.mpr ((mem_ball.mp hy).le.trans hk)), ofReal_one]
    intro z hz
    have hb (y) (hy : 2 ≤ ‖y‖) : χ y = 0 := by
      rw [show χ y = (b y : ℂ) from rfl, b.zero_of_le_dist (by rw [dist_zero_right]; exact hy),
        ofReal_zero]
    refine Eq.trans ?_ (hb z (by linarith))
    apply ContDiffBump.normed_convolution_eq_right
    intro y hy
    rw [hb z (by linarith)]
    apply hb
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_le_norm_add_norm_sub y z]
  intro Φ hΦ hl hm
  obtain ⟨u, hu, he, hc⟩ := exists_corrected_test μ hΦ hl e hχ
  refine ⟨u, hu, he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (by norm_num)), hc⟩
  rw [mass, mass, ← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ sq_nonneg _)
    ((hg i).memLp.norm.integrable_sq.mul_const _) (Eventually.of_forall fun z ↦ ?_)
  by_cases h : partialPair I (e i) χ z = 0
  · simp [g, h]
  obtain ⟨h₁, h₂⟩ := cutoff_partial b (e i) z h
  simp only [← mul_assoc, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, g]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (hm z h₁ h₂) 2)
    (by positivity)

end FractalUncertainty

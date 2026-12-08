/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Kingman's theorem: convexity of the spectral radius of an MGF matrix

Proves `convexOn_spectralRadius_mgf` via Kingman's 1961 log-convexity argument:
entrywise log-convexity of `c i j * mgf (X i j) μ z` (by Hölder's inequality) propagates
to all positive matrix powers by finite Hölder's inequality, then to the `L∞` operator norm,
and finally to the spectral radius via Gelfand's formula; weighted AM–GM yields convexity.
-/

@[expose] public section

namespace WantedExt.LinearAlgebra.SpectralRadiusMGFConvexWanted

section Helpers

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Operator Topology

private lemma finset_sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∑ i ∈ s, (u i) ^ a * (v i) ^ b ≤
      (∑ i ∈ s, u i) ^ a * (∑ i ∈ s, v i) ^ b := by
  have hconj : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div ha]; linarith
    · simp [hab]
  have h := Real.inner_le_Lp_mul_Lq s (fun i => (u i) ^ a) (fun i => (v i) ^ b) hconj
  have h1 : (∑ i ∈ s, |(u i) ^ a| ^ (1 / a)) ^ (1 / (1 / a)) = (∑ i ∈ s, u i) ^ a := by
    rw [one_div_one_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hu i hi) a), ← Real.rpow_mul (hu i hi),
      mul_one_div_cancel (ne_of_gt ha), Real.rpow_one]
  have h2 : (∑ i ∈ s, |(v i) ^ b| ^ (1 / b)) ^ (1 / (1 / b)) = (∑ i ∈ s, v i) ^ b := by
    rw [one_div_one_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hv i hi) b), ← Real.rpow_mul (hv i hi),
      mul_one_div_cancel (ne_of_gt hb), Real.rpow_one]
  rw [h1, h2] at h
  exact h

private lemma mgf_log_convex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} {x y a b : ℝ}
    (hx : x ∈ integrableExpSet X μ) (hy : y ∈ integrableExpSet X μ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    mgf X μ (a * x + b * y) ≤ (mgf X μ x) ^ a * (mgf X μ y) ^ b := by
  have hconj : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div ha]; linarith, by simp [hab]⟩
  have hfx_int : Integrable (fun ω => Real.exp (x * X ω)) μ := hx
  have hfy_int : Integrable (fun ω => Real.exp (y * X ω)) μ := hy
  let f : Ω → ℝ := fun ω => Real.exp (a * x * X ω)
  let g : Ω → ℝ := fun ω => Real.exp (b * y * X ω)
  have hf_nonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω => le_of_lt (Real.exp_pos _)
  have hg_nonneg : 0 ≤ᵐ[μ] g := Eventually.of_forall fun ω => le_of_lt (Real.exp_pos _)
  have hfp : (fun ω => f ω ^ (1 / a)) = fun ω => Real.exp (x * X ω) := by
    ext ω
    simp only [f, ← Real.exp_mul]
    congr 1
    field_simp [ne_of_gt ha]
  have hgq : (fun ω => g ω ^ (1 / b)) = fun ω => Real.exp (y * X ω) := by
    ext ω
    simp only [g, ← Real.exp_mul]
    congr 1
    field_simp [ne_of_gt hb]
  have hf_mem : MemLp f (ENNReal.ofReal (1 / a)) μ := by
    have hmeas : AEStronglyMeasurable f μ := by
      have h1 : f = fun ω => (Real.exp (x * X ω)) ^ a := by
        ext ω; simp only [f, ← Real.exp_mul]; congr 1; ring
      rw [h1]
      exact hfx_int.aestronglyMeasurable.aemeasurable.pow_const a |>.aestronglyMeasurable
    have hp_pos : (0 : ℝ) < 1 / a := one_div_pos.mpr ha
    rw [← integrable_norm_rpow_iff hmeas (by simp [ha]) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (le_of_lt hp_pos), Real.norm_eq_abs]
    have heq : (fun ω => |f ω| ^ (1 / a)) = fun ω => Real.exp (x * X ω) := by
      ext ω
      rw [abs_of_pos (Real.exp_pos _)]
      exact congrFun hfp ω
    rw [heq]
    exact hfx_int
  have hg_mem : MemLp g (ENNReal.ofReal (1 / b)) μ := by
    have hmeas : AEStronglyMeasurable g μ := by
      have h1 : g = fun ω => (Real.exp (y * X ω)) ^ b := by
        ext ω; simp only [g, ← Real.exp_mul]; congr 1; ring
      rw [h1]
      exact hfy_int.aestronglyMeasurable.aemeasurable.pow_const b |>.aestronglyMeasurable
    have hq_pos : (0 : ℝ) < 1 / b := one_div_pos.mpr hb
    rw [← integrable_norm_rpow_iff hmeas (by simp [hb]) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (le_of_lt hq_pos), Real.norm_eq_abs]
    have heq : (fun ω => |g ω| ^ (1 / b)) = fun ω => Real.exp (y * X ω) := by
      ext ω
      rw [abs_of_pos (Real.exp_pos _)]
      exact congrFun hgq ω
    rw [heq]
    exact hfy_int
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nonneg hg_nonneg
    hf_mem hg_mem
  have hprod : (fun ω => f ω * g ω) = fun ω => Real.exp ((a * x + b * y) * X ω) := by
    ext ω
    simp only [f, g, ← Real.exp_add]
    congr 1
    ring
  rw [hprod, hfp, hgq, one_div_one_div, one_div_one_div] at hholder
  exact hholder

private lemma matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (ih i m) (hM m j)

private lemma matrix_pow_entry_rpow_le {n : Type*} [Fintype n] [DecidableEq n]
    (P Q R : Matrix n n ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j) (hR : ∀ i j, 0 ≤ R i j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hRPQ : ∀ i j, R i j ≤ (P i j) ^ a * (Q i j) ^ b) :
    ∀ k : ℕ, 1 ≤ k → ∀ i j, (R ^ k) i j ≤ ((P ^ k) i j) ^ a * ((Q ^ k) i j) ^ b := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simpa only [zero_add, pow_one] using hRPQ
    · have ihk := ih (Nat.pos_of_ne_zero hk0)
      intro i j
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ m : n, (R ^ k) i m * R m j
          ≤ ∑ m : n, (((P ^ k) i m) ^ a * ((Q ^ k) i m) ^ b) *
              ((P m j) ^ a * (Q m j) ^ b) := by
            refine Finset.sum_le_sum fun m _ =>
              mul_le_mul (ihk i m) (hRPQ m j) (hR m j)
                (mul_nonneg (Real.rpow_nonneg (matrix_pow_nonneg P hP k i m) a)
                  (Real.rpow_nonneg (matrix_pow_nonneg Q hQ k i m) b))
        _ = ∑ m : n, ((P ^ k) i m * P m j) ^ a * ((Q ^ k) i m * Q m j) ^ b := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.mul_rpow (matrix_pow_nonneg P hP k i m) (hP m j),
              Real.mul_rpow (matrix_pow_nonneg Q hQ k i m) (hQ m j)]
            ring
        _ ≤ (∑ m : n, (P ^ k) i m * P m j) ^ a * (∑ m : n, (Q ^ k) i m * Q m j) ^ b :=
            finset_sum_rpow_mul_rpow_le Finset.univ _ _
              (fun m _ => mul_nonneg (matrix_pow_nonneg P hP k i m) (hP m j))
              (fun m _ => mul_nonneg (matrix_pow_nonneg Q hQ k i m) (hQ m j))
              ha hb hab

private lemma map_algebraMap_pow {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) :
    (M.map (algebraMap ℝ ℂ)) ^ k = (M ^ k).map (algebraMap ℝ ℂ) := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma linfty_opNorm_map_of_nonneg_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : ∀ i j, 0 ≤ M i j) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i : n, ∑ j : n, M i j ≤ C) :
    ‖M.map (algebraMap ℝ ℂ)‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : n => ∑ j : n, ‖(M.map (algebraMap ℝ ℂ)) i j‖₊) ≤
      Real.toNNReal C := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal C hC]
    have hterm : ∀ j : n, (‖(M.map (algebraMap ℝ ℂ)) i j‖₊ : ℝ) = M i j := fun j => by
      simp only [coe_nnNorm, Matrix.map_apply, Complex.coe_algebraMap, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hM i j)]
    simp_rw [hterm]
    exact hrow i
  calc ((Finset.univ.sup fun i : n => ∑ j : n, ‖(M.map (algebraMap ℝ ℂ)) i j‖₊ : NNReal) : ℝ)
      ≤ (Real.toNNReal C : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = C := Real.coe_toNNReal C hC

private lemma row_sum_le_linfty_opNorm_map {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : ∀ i j, 0 ≤ M i j) (i : n) :
    ∑ j : n, M i j ≤ ‖M.map (algebraMap ℝ ℂ)‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ j : n, ‖(M.map (algebraMap ℝ ℂ)) i j‖₊) ≤
      Finset.univ.sup fun r : n => ∑ j : n, ‖(M.map (algebraMap ℝ ℂ)) r j‖₊ :=
    Finset.le_sup (f := fun r : n => ∑ j : n, ‖(M.map (algebraMap ℝ ℂ)) r j‖₊) (Finset.mem_univ i)
  have hcoe := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_sum] at hcoe
  have hterm : ∀ j : n, (‖(M.map (algebraMap ℝ ℂ)) i j‖₊ : ℝ) = M i j := fun j => by
    simp only [coe_nnNorm, Matrix.map_apply, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hM i j)]
  simp_rw [hterm] at hcoe
  exact hcoe

private lemma tendsto_pow_norm_one_div_toReal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    Tendsto (fun k : ℕ => ‖M ^ k‖ ^ (1 / (k : ℝ))) atTop (𝓝 (spectralRadius ℂ M).toReal) := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  have hne : spectralRadius ℂ M ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnNorm M) ENNReal.coe_lt_top)
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M
  have h2 := (ENNReal.tendsto_toReal hne).comp h1
  refine h2.congr fun k => ?_
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

end Helpers

set_option linter.unusedDecidableInType false in
/-- The common domain of finite moment-generating functions contains zero and is convex,
and the spectral radius of a matrix of their nonnegative multiples is convex on that domain.
The random variables are measurable on a probability space. Finiteness of an MGF is expressed
by integrability of its exponential. The spectral radius is that of the complexified matrix,
which is finite for finite matrices, expressed as a real number using `ENNReal.toReal`.

Source: B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833, 2022,
Section 4, p. 1816, (9), and Appendix A, p. 1823, proof of Proposition 1
(DOI: 10.3982/ECTA17984). Their proof invokes J. F. C. Kingman, "A convexity property of
positive matrices", The Quarterly Journal of Mathematics 12(1):283–284, 1961
(DOI: 10.1093/qmath/12.1.283), cited here through Beare and Toda. -/
public theorem convexOn_spectralRadius_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : Type*} [Fintype n] [DecidableEq n]
    (X : n → n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (c : Matrix n n ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    let I : Set ℝ := {z | ∀ i j, z ∈ ProbabilityTheory.integrableExpSet (X i j) μ}
    let A : ℝ → Matrix n n ℝ :=
      fun z i j => c i j * ProbabilityTheory.mgf (X i j) μ z
    0 ∈ I ∧ ConvexOn ℝ I
      (fun z => (spectralRadius ℂ ((A z).map (algebraMap ℝ ℂ))).toReal) := by
  open Filter MeasureTheory ProbabilityTheory in
  open scoped Matrix.Norms.Operator Topology in
  intro I A
  have _ := hX
  have h0I : (0 : ℝ) ∈ I := fun i j => by
    simp [integrableExpSet]
  have hI_conv : Convex ℝ I := by
    intro x hx y hy a b ha hb hab i j
    exact convex_integrableExpSet (hx i j) (hy i j) ha hb hab
  refine ⟨h0I, hI_conv, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let P : Matrix n n ℝ := A x
  let Q : Matrix n n ℝ := A y
  let R : Matrix n n ℝ := A (a * x + b * y)
  have hA_nonneg : ∀ z i j, 0 ≤ A z i j := fun z i j =>
    mul_nonneg (hc i j) (mgf_nonneg)
  have hP : ∀ i j, 0 ≤ P i j := hA_nonneg x
  have hQ : ∀ i j, 0 ≤ Q i j := hA_nonneg y
  have hR : ∀ i j, 0 ≤ R i j := hA_nonneg (a * x + b * y)
  have hRPQ : ∀ i j, R i j ≤ (P i j) ^ a * (Q i j) ^ b := by
    intro i j
    have hmgf := mgf_log_convex μ (hx i j) (hy i j) ha_pos hb_pos hab
    calc R i j = c i j * mgf (X i j) μ (a * x + b * y) := rfl
      _ ≤ c i j * ((mgf (X i j) μ x) ^ a * (mgf (X i j) μ y) ^ b) :=
          mul_le_mul_of_nonneg_left hmgf (hc i j)
      _ = (c i j) ^ a * (c i j) ^ b * ((mgf (X i j) μ x) ^ a * (mgf (X i j) μ y) ^ b) := by
          rw [← Real.rpow_add' (hc i j) (by linarith : a + b ≠ 0), hab, Real.rpow_one]
      _ = (c i j * mgf (X i j) μ x) ^ a * (c i j * mgf (X i j) μ y) ^ b := by
          rw [Real.mul_rpow (hc i j) mgf_nonneg, Real.mul_rpow (hc i j) mgf_nonneg]
          ring
  let Pℂ : Matrix n n ℂ := P.map (algebraMap ℝ ℂ)
  let Qℂ : Matrix n n ℂ := Q.map (algebraMap ℝ ℂ)
  let Rℂ : Matrix n n ℂ := R.map (algebraMap ℝ ℂ)
  have hnorm_pow : ∀ k : ℕ, 1 ≤ k →
      ‖Rℂ ^ k‖ ^ (1 / (k : ℝ)) ≤
        (‖Pℂ ^ k‖ ^ (1 / (k : ℝ))) ^ a * (‖Qℂ ^ k‖ ^ (1 / (k : ℝ))) ^ b := by
    intro k hk
    have hentry := matrix_pow_entry_rpow_le P Q R hP hQ hR ha_pos hb_pos hab hRPQ k hk
    have hnorm_le : ‖Rℂ ^ k‖ ≤ ‖Pℂ ^ k‖ ^ a * ‖Qℂ ^ k‖ ^ b := by
      rw [show Rℂ ^ k = (R ^ k).map (algebraMap ℝ ℂ) from map_algebraMap_pow R k]
      refine linfty_opNorm_map_of_nonneg_le (R ^ k) (matrix_pow_nonneg R hR k) _
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (norm_nonneg _) b))
        fun i => ?_
      calc ∑ j : n, (R ^ k) i j
          ≤ ∑ j : n, ((P ^ k) i j) ^ a * ((Q ^ k) i j) ^ b :=
            Finset.sum_le_sum fun j _ => hentry i j
        _ ≤ (∑ j : n, (P ^ k) i j) ^ a * (∑ j : n, (Q ^ k) i j) ^ b :=
            finset_sum_rpow_mul_rpow_le Finset.univ _ _
              (fun j _ => matrix_pow_nonneg P hP k i j)
              (fun j _ => matrix_pow_nonneg Q hQ k i j)
              ha_pos hb_pos hab
        _ ≤ ‖Pℂ ^ k‖ ^ a * ‖Qℂ ^ k‖ ^ b := by
            rw [show Pℂ ^ k = (P ^ k).map (algebraMap ℝ ℂ) from map_algebraMap_pow P k,
              show Qℂ ^ k = (Q ^ k).map (algebraMap ℝ ℂ) from map_algebraMap_pow Q k]
            exact mul_le_mul
              (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => matrix_pow_nonneg P hP k i j)
                (row_sum_le_linfty_opNorm_map (P ^ k) (matrix_pow_nonneg P hP k) i) ha)
              (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => matrix_pow_nonneg Q hQ k i j)
                (row_sum_le_linfty_opNorm_map (Q ^ k) (matrix_pow_nonneg Q hQ k) i) hb)
              (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => matrix_pow_nonneg Q hQ k i j) b)
              (Real.rpow_nonneg (norm_nonneg _) a)
    have hk_nonneg : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    calc ‖Rℂ ^ k‖ ^ (1 / (k : ℝ))
        ≤ (‖Pℂ ^ k‖ ^ a * ‖Qℂ ^ k‖ ^ b) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_le hk_nonneg
      _ = (‖Pℂ ^ k‖ ^ a) ^ (1 / (k : ℝ)) * (‖Qℂ ^ k‖ ^ b) ^ (1 / (k : ℝ)) :=
          Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (norm_nonneg _) b)
      _ = (‖Pℂ ^ k‖ ^ (1 / (k : ℝ))) ^ a * (‖Qℂ ^ k‖ ^ (1 / (k : ℝ))) ^ b := by
          rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
            mul_comm a, mul_comm b]
  have hlimR := tendsto_pow_norm_one_div_toReal Rℂ
  have hlimP := tendsto_pow_norm_one_div_toReal Pℂ
  have hlimQ := tendsto_pow_norm_one_div_toReal Qℂ
  have hlim_rhs :
      Tendsto (fun k : ℕ => (‖Pℂ ^ k‖ ^ (1 / (k : ℝ))) ^ a * (‖Qℂ ^ k‖ ^ (1 / (k : ℝ))) ^ b)
        atTop (𝓝 (((spectralRadius ℂ Pℂ).toReal) ^ a * ((spectralRadius ℂ Qℂ).toReal) ^ b)) := by
    have hp : Tendsto (fun k : ℕ => (‖Pℂ ^ k‖ ^ (1 / (k : ℝ))) ^ a) atTop
        (𝓝 (((spectralRadius ℂ Pℂ).toReal) ^ a)) :=
      (Real.continuousAt_rpow_const _ a (Or.inr ha)).tendsto.comp hlimP
    have hq : Tendsto (fun k : ℕ => (‖Qℂ ^ k‖ ^ (1 / (k : ℝ))) ^ b) atTop
        (𝓝 (((spectralRadius ℂ Qℂ).toReal) ^ b)) :=
      (Real.continuousAt_rpow_const _ b (Or.inr hb)).tendsto.comp hlimQ
    exact hp.mul hq
  have hlog_conv :
      (spectralRadius ℂ Rℂ).toReal ≤
        ((spectralRadius ℂ Pℂ).toReal) ^ a * ((spectralRadius ℂ Qℂ).toReal) ^ b :=
    le_of_tendsto_of_tendsto' hlimR hlim_rhs fun k => by
      by_cases hk : 1 ≤ k
      · exact hnorm_pow k hk
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
  exact le_trans hlog_conv
    (Real.geom_mean_le_arith_mean2_weighted ha hb ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab)

end WantedExt.LinearAlgebra.SpectralRadiusMGFConvexWanted

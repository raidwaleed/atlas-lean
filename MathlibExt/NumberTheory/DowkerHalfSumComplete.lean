/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WatsonAlternatingBounds
public import MathlibExt.NumberTheory.WatsonCoshIntegral
public import MathlibExt.NumberTheory.WatsonCotangentDerivatives
public import MathlibExt.NumberTheory.DowkerHalfSumWatsonCosSumSixthLimits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace MetaMathlibExt

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology Nat

section Helpers

/-! ### Part 1: Cotangent partial fractions, odd derivatives, and `a = π / 2` -/

/-- Finite sum of `IntegrableOn` functions is `IntegrableOn`. -/
private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrableOn_zero
  | insert a s ha ih =>
    have ha' : IntegrableOn (f a) A := hf a (Finset.mem_insert_self a s)
    have hs' : IntegrableOn (fun t => ∑ i ∈ s, f i t) A :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, f i t) =
        (fun t => f a t) + (fun t => ∑ i ∈ s, f i t) := by
      ext t; simp [Finset.sum_insert ha]
    rw [heq]
    exact ha'.add hs'

/-- Integral of a finite sum of `IntegrableOn` functions equals the sum of their integrals. -/
private lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    ∫ t in A, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in A, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : IntegrableOn (f a) A := hf a (Finset.mem_insert_self a s)
    have hs' : IntegrableOn (fun t => ∑ i ∈ s, f i t) A :=
      integrableOn_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha' hs', ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Split a `ℕ`-indexed `tsum` into even and odd indices without higher-order unification issues. -/
private lemma tsum_even_add_odd {f : ℕ → ℝ} (he : Summable (fun k => f (2 * k)))
    (ho : Summable (fun k => f (2 * k + 1))) :
    (∑' k, f (2 * k)) + (∑' k, f (2 * k + 1)) = ∑' m, f m :=
  (he.hasSum.even_add_odd ho.hasSum).tsum_eq.symm

/-- For `0 < a < π` and `k : ℤ`, `a + k * π ≠ 0`. -/
private lemma add_int_mul_pi_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi) (k : ℤ) :
    a + (k : ℝ) * Real.pi ≠ 0 := by
  intro h
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 < a + (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    linarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have : a + (k : ℝ) * Real.pi < 0 := by nlinarith [Real.pi_pos]
    linarith

/-- Summability of `1 / (a + k * π) ^ (2 * r)` over `k : ℤ` for `r ≥ 1` and `0 < a < π`. -/
private lemma summable_inv_add_int_mul_pi_pow {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi)
    {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun k : ℤ => 1 / (a + (k : ℝ) * Real.pi) ^ (2 * r)) := by
  have hpos_branch : Summable (fun m : ℕ => 1 / (a + (m : ℝ) * Real.pi) ^ (2 * r)) := by
    rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun m : ℕ =>
        (1 / Real.pi ^ (2 * r)) * (((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹) :=
      ((summable_nat_add_iff 1).mpr
        ((Real.summable_nat_pow_inv (p := 2 * r)).mpr (by omega))).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hbase
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) * Real.pi := mul_pos (by positivity) Real.pi_pos
    have hge : ((m + 1 : ℕ) : ℝ) * Real.pi ≤ a + ((m + 1 : ℕ) : ℝ) * Real.pi := by linarith
    calc 1 / (a + ((m + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r)
        ≤ 1 / (((m + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) :=
          one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hge _)
      _ = (1 / Real.pi ^ (2 * r)) * (((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹ := by
          rw [mul_pow, one_div, mul_inv, mul_comm]; ring
  have hneg_branch : Summable (fun m : ℕ => 1 / (a + (-(m : ℤ) : ℝ) * Real.pi) ^ (2 * r)) := by
    rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun m : ℕ =>
        (1 / Real.pi ^ (2 * r)) * (((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹) :=
      ((summable_nat_add_iff 1).mpr
        ((Real.summable_nat_pow_inv (p := 2 * r)).mpr (by omega))).mul_left _
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun m => by
      have : (0 : ℝ) ≤ (a + (-(↑(m + 1 + 1) : ℤ) : ℝ) * Real.pi) ^ (2 * r) :=
        Even.pow_nonneg (even_two_mul r) _
      exact div_nonneg zero_le_one this) (fun m => ?_) hbase
    have hle : ((m + 1 : ℕ) : ℝ) * Real.pi ≤
        - (a + (-(↑(m + 1 + 1) : ℤ) : ℝ) * Real.pi) := by
      push_cast
      nlinarith [Real.pi_pos]
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) * Real.pi := mul_pos (by positivity) Real.pi_pos
    have hsq : (a + (-(↑(m + 1 + 1) : ℤ) : ℝ) * Real.pi) ^ (2 * r) =
        (-(a + (-(↑(m + 1 + 1) : ℤ) : ℝ) * Real.pi)) ^ (2 * r) :=
      (Even.neg_pow (even_two_mul r) _).symm
    rw [hsq]
    calc 1 / (-(a + (-(↑(m + 1 + 1) : ℤ) : ℝ) * Real.pi)) ^ (2 * r)
        ≤ 1 / (((m + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) :=
          one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hle _)
      _ = (1 / Real.pi ^ (2 * r)) * (((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹ := by
          rw [mul_pow, one_div, mul_inv, mul_comm]; ring
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos_branch, by simpa using hneg_branch⟩

/-- Imaginary part of `-Complex.cot (a + t * I)` equals
`sinh (2 * t) / (cosh (2 * t) - cos (2 * a))`. -/
private lemma neg_im_cot_add_mul_I {a t : ℝ} (ht : 0 < t) :
    -(Complex.cot ((a : ℂ) + (t : ℂ) * Complex.I)).im =
      Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * a)) := by
  rw [Complex.cot, Complex.cos_add, Complex.sin_add]
  have hcosI : Complex.cos ((t : ℂ) * Complex.I) = (Real.cosh t : ℂ) := by
    rw [Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsinI : Complex.sin ((t : ℂ) * Complex.I) = (Real.sinh t : ℂ) * Complex.I := by
    rw [Complex.sin_mul_I, Complex.ofReal_sinh]
  rw [hcosI, hsinI, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set ca := Real.cos a
  set sa := Real.sin a
  set ct := Real.cosh t
  set st := Real.sinh t
  have hden_pos : 0 < (sa * ct) ^ 2 + (ca * st) ^ 2 := by
    have hst : 0 < st := by
      simp only [st, Real.sinh_eq]
      have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
      linarith
    have hct : 0 < ct := Real.cosh_pos t
    have h1 : sa ^ 2 + ca ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    have h2 : ct ^ 2 - st ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    nlinarith [sq_nonneg sa, sq_nonneg ca, sq_nonneg st, sq_nonneg ct]
  have hden_eq : 2 * ((sa * ct) ^ 2 + (ca * st) ^ 2) = Real.cosh (2 * t) - Real.cos (2 * a) := by
    have h1 : Real.cosh (2 * t) = ct ^ 2 + st ^ 2 := by
      rw [two_mul, Real.cosh_add]; ring
    have h2 : Real.cos (2 * a) = ca ^ 2 - sa ^ 2 := Real.cos_two_mul' a
    have h3 : sa ^ 2 + ca ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    have h4 : ct ^ 2 - st ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    nlinarith
  have hnum_eq : 2 * (sa * ct * (sa * st) + ca * ct * (ca * st)) = Real.sinh (2 * t) := by
    have h1 : Real.sinh (2 * t) = 2 * st * ct := Real.sinh_two_mul t
    have h3 : sa ^ 2 + ca ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    have hfac : sa * ct * (sa * st) + ca * ct * (ca * st) = (sa ^ 2 + ca ^ 2) * (st * ct) := by
      ring
    rw [hfac, h3, one_mul, h1]
    ring
  have hdiv_im :
      (((ca : ℂ) * (ct : ℂ) - (sa : ℂ) * ((st : ℂ) * Complex.I)) /
        ((sa : ℂ) * (ct : ℂ) + (ca : ℂ) * ((st : ℂ) * Complex.I))).im =
      -((sa * ct * (sa * st) + ca * ct * (ca * st)) / ((sa * ct) ^ 2 + (ca * st) ^ 2)) := by
    rw [Complex.div_im]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.normSq_apply]
    ring
  rw [hdiv_im, neg_neg, ← hnum_eq, ← hden_eq]
  have hden_ne : (sa * ct) ^ 2 + (ca * st) ^ 2 ≠ 0 := hden_pos.ne'
  field_simp [hden_ne]

/-- Partial fraction expansion of `sinh (2 * t) / (cosh (2 * t) - cos (2 * a))` for `0 < a < π`
and `t > 0`. -/
private lemma sinh_div_cosh_sub_cos_eq_tsum {a t : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi)
    (ht : 0 < t) :
    Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * a)) =
      ∑' k : ℤ, t / ((a + (k : ℝ) * Real.pi) ^ 2 + t ^ 2) := by
  let z : ℂ := ((a / Real.pi : ℝ) : ℂ) + ((t / Real.pi : ℝ) : ℂ) * Complex.I
  have hz_im : 0 < z.im := by simp [z, div_pos ht Real.pi_pos]
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp [z] at him
    linarith [div_pos ht Real.pi_pos]
  have hz_ne : ∀ k : ℤ, z ≠ (k : ℂ) := fun k hk => hz ⟨k, hk.symm⟩
  have hrep := cot_series_rep' hz
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiz : (Real.pi : ℂ) * z = (a : ℂ) + (t : ℂ) * Complex.I := by
    simp only [z, Complex.ofReal_div]
    field_simp [hpi_ne]
  have hcot_im := neg_im_cot_add_mul_I (a := a) ht
  -- Take imaginary part of `hrep` divided by `π`
  have him_rep : (Complex.cot ((a : ℂ) + (t : ℂ) * Complex.I)).im =
      (1 / ((a : ℂ) + (t : ℂ) * Complex.I)).im +
      ∑' m : ℕ, (1 / ((a : ℂ) + (t : ℂ) * Complex.I - ((m + 1 : ℕ) : ℂ) * Real.pi) +
        1 / ((a : ℂ) + (t : ℂ) * Complex.I + ((m + 1 : ℕ) : ℂ) * Real.pi)).im := by
    have hdiv : Complex.cot ((a : ℂ) + (t : ℂ) * Complex.I) -
        1 / ((a : ℂ) + (t : ℂ) * Complex.I) =
        ∑' m : ℕ, (1 / ((a : ℂ) + (t : ℂ) * Complex.I - ((m + 1 : ℕ) : ℂ) * Real.pi) +
          1 / ((a : ℂ) + (t : ℂ) * Complex.I + ((m + 1 : ℕ) : ℂ) * Real.pi)) := by
      have h1 := congrArg (· / (Real.pi : ℂ)) hrep
      rw [hpiz, sub_div, mul_div_cancel_left₀ _ hpi_ne] at h1
      have h2 : 1 / z / (Real.pi : ℂ) = 1 / ((a : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← hpiz]; field_simp [hpi_ne]
      rw [h2, ← tsum_div_const] at h1
      rw [h1]
      refine tsum_congr fun m => ?_
      rw [← hpiz]
      have hm1 : z - ((m : ℂ) + 1) ≠ 0 :=
        fun heq => hz_ne (m + 1 : ℤ) (by push_cast; linear_combination heq)
      have hm2 : z + ((m : ℂ) + 1) ≠ 0 :=
        fun heq => hz_ne (-(m + 1 : ℤ)) (by push_cast; linear_combination heq)
      push_cast
      field_simp [hpi_ne, hm1, hm2]
    have hsumm_c : Summable (fun m : ℕ =>
        1 / ((a : ℂ) + (t : ℂ) * Complex.I - ((m + 1 : ℕ) : ℂ) * Real.pi) +
        1 / ((a : ℂ) + (t : ℂ) * Complex.I + ((m + 1 : ℕ) : ℂ) * Real.pi)) := by
      have hs := (summable_cotTerm hz).div_const (Real.pi : ℂ)
      refine hs.congr fun m => ?_
      dsimp only [cotTerm]
      rw [← hpiz]
      have hm1 : z - ((m : ℂ) + 1) ≠ 0 :=
        fun heq => hz_ne (m + 1 : ℤ) (by push_cast; linear_combination heq)
      have hm2 : z + ((m : ℂ) + 1) ≠ 0 :=
        fun heq => hz_ne (-(m + 1 : ℤ)) (by push_cast; linear_combination heq)
      push_cast
      field_simp [hpi_ne, hm1, hm2]
    have him := congrArg Complex.im hdiv
    rw [Complex.sub_im, Complex.im_tsum hsumm_c] at him
    linarith
  have him_term : ∀ c : ℝ, (1 / ((c : ℂ) + (t : ℂ) * Complex.I)).im = -t / (c ^ 2 + t ^ 2) := by
    intro c
    rw [one_div, Complex.inv_im, Complex.normSq_apply]
    simp
    ring
  have hterm_eq : ∀ m : ℕ,
      -(1 / ((a : ℂ) + (t : ℂ) * Complex.I - ((m + 1 : ℕ) : ℂ) * Real.pi) +
        1 / ((a : ℂ) + (t : ℂ) * Complex.I + ((m + 1 : ℕ) : ℂ) * Real.pi)).im =
      t / ((a + (-(m + 1 : ℕ) : ℤ) * Real.pi) ^ 2 + t ^ 2) +
      t / ((a + ((m + 1 : ℕ) : ℤ) * Real.pi) ^ 2 + t ^ 2) := by
    intro m
    have h1 : (a : ℂ) + (t : ℂ) * Complex.I - ((m + 1 : ℕ) : ℂ) * Real.pi =
        ((a + (-(m + 1 : ℕ) : ℤ) * Real.pi : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (a : ℂ) + (t : ℂ) * Complex.I + ((m + 1 : ℕ) : ℂ) * Real.pi =
        ((a + ((m + 1 : ℕ) : ℤ) * Real.pi : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.add_im, h1, h2, him_term, him_term]
    ring
  have hsumm_z : Summable (fun k : ℤ => t / ((a + (k : ℝ) * Real.pi) ^ 2 + t ^ 2)) := by
    have hbase := (summable_inv_add_int_mul_pi_pow ha0 ha1 (r := 1) le_rfl).mul_left t
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hbase
    have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ 2 :=
      sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)
    have hle : (a + (k : ℝ) * Real.pi) ^ 2 ≤ (a + (k : ℝ) * Real.pi) ^ 2 + t ^ 2 := by nlinarith
    calc t / ((a + (k : ℝ) * Real.pi) ^ 2 + t ^ 2)
        ≤ t / (a + (k : ℝ) * Real.pi) ^ 2 := div_le_div_of_nonneg_left ht.le hpos hle
      _ = t * (1 / (a + (k : ℝ) * Real.pi) ^ (2 * 1)) := by ring
  rw [← hcot_im, him_rep, neg_add, him_term a, neg_div, neg_neg, ← tsum_neg]
  simp_rw [hterm_eq]
  let g (k : ℤ) : ℝ := t / ((a + (k : ℝ) * Real.pi) ^ 2 + t ^ 2)
  have hg0 : g 0 = t / (a ^ 2 + t ^ 2) := by simp [g]
  rw [← hg0]
  change g 0 + ∑' m : ℕ, (g (-((m + 1 : ℕ) : ℤ)) + g ((m + 1 : ℕ) : ℤ)) = ∑' k : ℤ, g k
  have hsumm_g : Summable g := hsumm_z
  rw [← tsum_nat_add_neg_add_one hsumm_g]
  have hpos : Summable (fun m : ℕ => g m) :=
    (summable_int_iff_summable_nat_and_neg.mp hsumm_g).1
  have hneg0 : Summable (fun m : ℕ => g (-(m : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hsumm_g).2
  have hpos1 : Summable (fun m : ℕ => g ((m + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr hpos
  have hneg1 : Summable (fun m : ℕ => g (-((m + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr hneg0
  have hneg_eq : ∀ m : ℕ, g (-((m : ℤ) + 1)) = g (-((m + 1 : ℕ) : ℤ)) := fun m => by congr 1
  simp_rw [hneg_eq]
  rw [hneg1.tsum_add hpos1, hpos.tsum_add hneg1, hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero]
  ring

/-- Odd derivatives of `Real.cot` at `0 < a < π`:
`iteratedDeriv (2 * r - 1) Real.cot a = -(2 * r - 1)! * ∑' k : ℤ, 1 / (a + k * π) ^ (2 * r)`. -/
private lemma iteratedDeriv_cot_odd_eq_tsum {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi)
    {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv (2 * r - 1) Real.cot a =
      -((Nat.factorial (2 * r - 1) : ℝ)) *
        ∑' k : ℤ, 1 / (a + (k : ℝ) * Real.pi) ^ (2 * r) := by
  set m : ℕ := 2 * r - 1
  have hm1 : 1 ≤ m := by omega
  have hm_odd : m + 1 = 2 * r := by omega
  -- Compare `iteratedDeriv m Complex.cot` on `ℂ` with `iteratedDeriv m Real.cot` at `a : ℝ`
  have hsin_ne : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha0 ha1).ne'
  have hU_open : IsOpen {z : ℂ | Complex.sin z ≠ 0} :=
    isOpen_ne.preimage Complex.continuous_sin
  have haU : (a : ℂ) ∈ {z : ℂ | Complex.sin z ≠ 0} := by
    simp [← Complex.ofReal_sin, hsin_ne]
  have hcot_analytic : ContDiffOn ℂ ⊤ Complex.cot {z : ℂ | Complex.sin z ≠ 0} := by
    intro z hz
    exact (Complex.contDiff_cos.contDiffAt.div Complex.contDiff_sin.contDiffAt hz).contDiffWithinAt
  have hcot_real_eq :
      ((iteratedDeriv m Real.cot a : ℝ) : ℂ) = iteratedDeriv m Complex.cot (a : ℂ) := by
    have hcomp : ∀ k : ℕ, ∀ x : ℝ, Real.sin x ≠ 0 →
        ((iteratedDeriv k Real.cot x : ℝ) : ℂ) = iteratedDeriv k Complex.cot (x : ℂ) := by
      intro k
      induction k with
      | zero =>
        intro x _
        simp only [iteratedDeriv_zero]
        rw [Real.cot_eq_cos_div_sin, Complex.cot, Complex.ofReal_div,
          Complex.ofReal_cos, Complex.ofReal_sin]
      | succ k ih =>
        intro x hx
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hxU : (x : ℂ) ∈ {z : ℂ | Complex.sin z ≠ 0} := by
          simp [← Complex.ofReal_sin, hx]
        have hdiffC : DifferentiableAt ℂ (iteratedDeriv k Complex.cot) (x : ℂ) := by
          have hdW : DifferentiableAt ℂ
              (iteratedDerivWithin k Complex.cot {z : ℂ | Complex.sin z ≠ 0}) (x : ℂ) :=
            (hcot_analytic.differentiableOn_iteratedDerivWithin (by simp)
              hU_open.uniqueDiffOn).differentiableAt (hU_open.mem_nhds hxU)
          refine hdW.congr_of_eventuallyEq ?_
          filter_upwards [hU_open.mem_nhds hxU] with z hz
          exact (iteratedDerivWithin_of_isOpen hU_open hz).symm
        have hhdC : HasDerivAt (fun y : ℝ => iteratedDeriv k Complex.cot (y : ℂ))
            (deriv (iteratedDeriv k Complex.cot) (x : ℂ)) x := by
          simpa using hdiffC.hasDerivAt.comp_ofReal
        have hhdR : HasDerivAt (fun y : ℝ => ((iteratedDeriv k Real.cot y : ℝ) : ℂ))
            (deriv (iteratedDeriv k Complex.cot) (x : ℂ)) x := by
          refine hhdC.congr_of_eventuallyEq ?_
          have hnhds : {y : ℝ | Real.sin y ≠ 0} ∈ 𝓝 x :=
            (isOpen_ne.preimage Real.continuous_sin).mem_nhds hx
          filter_upwards [hnhds] with y hy
          exact ih y hy
        have hhdR' : HasDerivAt (fun y : ℝ => ((iteratedDeriv k Real.cot y : ℝ) : ℂ))
            ((deriv (iteratedDeriv k Real.cot) x : ℝ) : ℂ) x := by
          have hdR : DifferentiableAt ℝ (iteratedDeriv k Real.cot) x := by
            have hfun : (Complex.reCLM ∘ fun y : ℝ => ((iteratedDeriv k Real.cot y : ℝ) : ℂ)) =
                iteratedDeriv k Real.cot := by ext y; simp
            rw [← hfun]
            exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hhdR).differentiableAt
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdR.hasDerivAt)
        exact hhdR'.unique hhdR
    exact hcomp m a hsin_ne
  -- Now evaluate `iteratedDeriv m Complex.cot (a : ℂ)` as limit from upper half-plane `a + i * ε`
  have hlim_lhs : Tendsto (fun ε : ℝ => iteratedDeriv m Complex.cot ((a : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv m Complex.cot (a : ℂ))) := by
    have hcont : ContinuousAt (iteratedDeriv m Complex.cot) (a : ℂ) := by
      have hcW : ContinuousAt
          (iteratedDerivWithin m Complex.cot {z : ℂ | Complex.sin z ≠ 0}) (a : ℂ) :=
        (hcot_analytic.continuousOn_iteratedDerivWithin (by simp)
          hU_open.uniqueDiffOn).continuousAt (hU_open.mem_nhds haU)
      refine hcW.congr ?_
      filter_upwards [hU_open.mem_nhds haU] with z hz
      exact iteratedDerivWithin_of_isOpen hU_open hz
    have harg : Tendsto (fun ε : ℝ => (a : ℂ) + (ε : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) := by
      have : Tendsto (fun ε : ℝ => (a : ℂ) + (ε : ℂ) * Complex.I)
          (𝓝 (0 : ℝ)) (𝓝 (a : ℂ)) := by
        simpa using (tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds))
      exact this.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp harg
  -- For `ε > 0`, relate `iteratedDeriv m Complex.cot (a + ε I)` to `cot_pi_mul`
  have hUHP : ∀ ε : ℝ, 0 < ε →
      iteratedDeriv m Complex.cot ((a : ℂ) + (ε : ℂ) * Complex.I) =
      (-1 : ℂ) ^ m * (m ! : ℂ) *
        ∑' k : ℤ, 1 / ((a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi) ^ (m + 1) := by
    intro ε hε
    let z : ℂ := ((a / Real.pi : ℝ) : ℂ) + ((ε / Real.pi : ℝ) : ℂ) * Complex.I
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < z.im
      simp [z, div_pos hε Real.pi_pos]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpiz : (Real.pi : ℂ) * z = (a : ℂ) + (ε : ℂ) * Complex.I := by
      simp only [z, Complex.ofReal_div]; field_simp [hpi_ne]
    have h1 := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hm1 hz
    rw [iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz] at h1
    have hscale : iteratedDeriv m (fun x : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x)) z =
        (Real.pi : ℂ) ^ (m + 1) * iteratedDeriv m Complex.cot ((Real.pi : ℂ) * z) := by
      have hcomp_mul : ∀ k : ℕ, ∀ w : ℂ,
          iteratedDeriv k (fun x : ℂ => Complex.cot ((Real.pi : ℂ) * x)) w =
            (Real.pi : ℂ) ^ k * iteratedDeriv k Complex.cot ((Real.pi : ℂ) * w) := by
        intro k
        induction k with
        | zero => intro w; simp
        | succ k ih =>
          intro w
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfn : iteratedDeriv k (fun x : ℂ => Complex.cot ((Real.pi : ℂ) * x)) =
              fun x : ℂ => (Real.pi : ℂ) ^ k * iteratedDeriv k Complex.cot ((Real.pi : ℂ) * x) :=
            funext ih
          rw [hfn, deriv_const_mul_field, deriv_comp_mul_left, pow_succ]
          ring
      rw [iteratedDeriv_const_mul_field, hcomp_mul m z, pow_succ']
      ring
    rw [hscale, hpiz] at h1
    have h2 := congrArg (· / (Real.pi : ℂ) ^ (m + 1)) h1
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hpi_ne)] at h2
    rw [h2, mul_div_assoc, ← tsum_div_const]
    congr 1
    refine tsum_congr fun k => ?_
    rw [← hpiz]
    have hpi_pow : ((Real.pi : ℂ) * z + (k : ℂ) * Real.pi) ^ (m + 1) =
        (Real.pi : ℂ) ^ (m + 1) * (z + (k : ℂ)) ^ (m + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpi_pow, div_div, mul_comm ((z + (k : ℂ)) ^ (m + 1))]
  -- Dominated convergence for the `ℤ`-series as `ε → 0+`
  have hlim_rhs : Tendsto (fun ε : ℝ =>
      (-1 : ℂ) ^ m * (m ! : ℂ) *
        ∑' k : ℤ, 1 / ((a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi) ^ (m + 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℂ) ^ m * (m ! : ℂ) *
        ∑' k : ℤ, 1 / ((a : ℂ) + (k : ℂ) * Real.pi) ^ (m + 1))) := by
    refine tendsto_const_nhds.mul ?_
    have hbound_summ : Summable (fun k : ℤ => 1 / (a + (k : ℝ) * Real.pi) ^ (2 * r)) :=
      summable_inv_add_int_mul_pi_pow ha0 ha1 hr
    refine tendsto_tsum_of_dominated_convergence hbound_summ (fun k => ?_) ?_
    · have hne : (a : ℂ) + (k : ℂ) * Real.pi ≠ 0 := by
        exact_mod_cast add_int_mul_pi_ne_zero ha0 ha1 k
      have hcont : ContinuousAt (fun ε : ℝ =>
          1 / ((a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi) ^ (m + 1)) 0 := by
        refine ContinuousAt.div continuousAt_const ?_ (pow_ne_zero _ (by simpa using hne))
        fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε k
      rw [norm_div, norm_one, norm_pow, hm_odd]
      have hre :
          ((a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi).re = a + (k : ℝ) * Real.pi := by
        simp
      have hle_norm : |a + (k : ℝ) * Real.pi| ≤
          ‖(a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi‖ := by
        rw [← hre]; exact Complex.abs_re_le_norm _
      have hpos_a : 0 < |a + (k : ℝ) * Real.pi| :=
        abs_pos.mpr (add_int_mul_pi_ne_zero ha0 ha1 k)
      calc 1 / ‖(a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi‖ ^ (2 * r)
          ≤ 1 / |a + (k : ℝ) * Real.pi| ^ (2 * r) :=
            one_div_le_one_div_of_le (pow_pos hpos_a _) (pow_le_pow_left₀ hpos_a.le hle_norm _)
        _ = 1 / (a + (k : ℝ) * Real.pi) ^ (2 * r) := by
            rw [pow_mul, sq_abs, ← pow_mul]
  have hlim_eq : iteratedDeriv m Complex.cot (a : ℂ) =
      (-1 : ℂ) ^ m * (m ! : ℂ) *
        ∑' k : ℤ, 1 / ((a : ℂ) + (k : ℂ) * Real.pi) ^ (m + 1) := by
    have hlim_lhs' : Tendsto (fun ε : ℝ =>
        (-1 : ℂ) ^ m * (m ! : ℂ) *
          ∑' k : ℤ, 1 / ((a : ℂ) + (ε : ℂ) * Complex.I + (k : ℂ) * Real.pi) ^ (m + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv m Complex.cot (a : ℂ))) := by
      refine hlim_lhs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hUHP ε hε
    exact tendsto_nhds_unique hlim_lhs' hlim_rhs
  have hodd_neg : (-1 : ℂ) ^ m = -1 := by
    have : Odd m := ⟨r - 1, by omega⟩
    exact this.neg_one_pow
  rw [← hcot_real_eq, hodd_neg, hm_odd] at hlim_eq
  have htsum_cast : (∑' k : ℤ, 1 / ((a : ℂ) + (k : ℂ) * Real.pi) ^ (2 * r)) =
      ((∑' k : ℤ, 1 / (a + (k : ℝ) * Real.pi) ^ (2 * r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    push_cast; rfl
  rw [htsum_cast] at hlim_eq
  have hre_eq := congrArg Complex.re hlim_eq
  simpa [m] using hre_eq

/-- Evaluation of `iteratedDeriv (2 * r - 1) Real.cot (Real.pi / 2)`
in terms of `bernoulli (2 * r)`. -/
private lemma iteratedDeriv_cot_odd_pi_div_two {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv (2 * r - 1) Real.cot (Real.pi / 2) =
      -((-1 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) - 1) *
        ((bernoulli (2 * r) : ℚ) : ℝ) / (2 * (r : ℝ))) := by
  have ha0 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have ha1 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  rw [iteratedDeriv_cot_odd_eq_tsum ha0 ha1 hr]
  -- Evaluate `∑' k : ℤ, 1 / (π/2 + k*π)^(2r) = (2/π)^(2r) * 2 * (1 - 2^(-2r)) * ζ(2r)`
  have hzeta := hasSum_zeta_nat (k := r) (by omega)
  have hsumm_nat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * r)) := hzeta.summable
  have hodd_sum : HasSum (fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r))
      ((1 - 1 / (2 : ℝ) ^ (2 * r)) *
        ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
          ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ))) := by
    have heven : HasSum (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ (2 * r))
        ((1 / (2 : ℝ) ^ (2 * r)) *
          ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
            ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ))) := by
      have h1 := hzeta.mul_left (1 / (2 : ℝ) ^ (2 * r))
      refine h1.congr_fun fun m => ?_
      push_cast
      rw [mul_pow, one_div_mul_one_div]
    have hodd_summ : Summable (fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r)) :=
      hsumm_nat.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    have hsplit_hs : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * r))
        ((∑' m : ℕ, 1 / ((2 * m : ℕ) : ℝ) ^ (2 * r)) +
          ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r)) :=
      HasSum.even_add_odd heven.summable.hasSum hodd_summ.hasSum
    have hsplit := hsplit_hs.tsum_eq
    have heven_eq := heven.tsum_eq
    have hsum_eq : ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r) =
        (1 - 1 / (2 : ℝ) ^ (2 * r)) *
          ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
            ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ)) := by
      have htot := hzeta.tsum_eq
      linarith [hsplit, heven_eq, htot]
    rw [← hsum_eq]
    exact hodd_summ.hasSum
  have htsum_z : (∑' k : ℤ, 1 / (Real.pi / 2 + (k : ℝ) * Real.pi) ^ (2 * r)) =
      2 * (2 / Real.pi) ^ (2 * r) * ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r) := by
    have hsz := summable_inv_add_int_mul_pi_pow ha0 ha1 hr
    rw [← tsum_nat_add_neg_add_one hsz]
    have hpos_eq : ∀ m : ℕ, 1 / (Real.pi / 2 + (m : ℝ) * Real.pi) ^ (2 * r) =
        (2 / Real.pi) ^ (2 * r) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r)) := by
      intro m
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1 : Real.pi / 2 + (m : ℝ) * Real.pi = ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
        push_cast; ring
      rw [h1, mul_pow, div_pow, div_pow]
      field_simp [hpi]
    have hneg_eq : ∀ m : ℕ,
        1 / (Real.pi / 2 + ((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi) ^ (2 * r) =
        (2 / Real.pi) ^ (2 * r) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r)) := by
      intro m
      have h1 : Real.pi / 2 + ((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi =
          -(((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)) := by
        push_cast; ring
      rw [h1, Even.neg_pow (even_two_mul r), mul_pow, div_pow, div_pow]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    have hsum_eq : ∀ m : ℕ,
        1 / (Real.pi / 2 + ((m : ℤ) : ℝ) * Real.pi) ^ (2 * r) +
          1 / (Real.pi / 2 + ((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi) ^ (2 * r) =
        (2 * (2 / Real.pi) ^ (2 * r)) * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * r)) := by
      intro m
      rw [Int.cast_natCast, hpos_eq m, hneg_eq m]
      ring
    simp_rw [hsum_eq, tsum_mul_left]
  rw [htsum_z, hodd_sum.tsum_eq]
  have hfac : (Nat.factorial (2 * r) : ℝ) = (2 * (r : ℝ)) * (Nat.factorial (2 * r - 1) : ℝ) := by
    have h1 : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast
    have : ((2 * r - 1 : ℕ) : ℝ) + 1 = 2 * (r : ℝ) := by
      have : (2 * r - 1 : ℕ) + 1 = 2 * r := by omega
      exact_mod_cast this
    rw [this]
  have hpow2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
    have h1 : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hsign : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r - 1) := by
    have h1 : r + 1 = (r - 1) + 2 := by omega
    rw [h1, pow_add, neg_one_sq, mul_one]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hfac_ne : (Nat.factorial (2 * r - 1) : ℝ) ≠ 0 := by positivity
  rw [hfac, hsign, div_pow]
  field_simp [hpi_ne, hr_ne, hfac_ne]
  rw [hpow2]
  ring

/-! ### Part 2: Fermi–Dirac moment integral -/

/-- For `c > 0` and `k : ℕ`, `t ^ k * exp (-c * t)` is integrable on `Ioi 0`. -/
private lemma integrableOn_pow_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-c * t)) (Ioi 0) := by
  have hdom := (integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0).const_mul
    ((k ! : ℝ) / (c / 2) ^ k)
  refine hdom.mono' ?_ ?_
  · exact (by fun_prop : Continuous (fun t : ℝ => t ^ k * Real.exp (-c * t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hle := Real.pow_div_factorial_le_exp (c / 2 * t) (by positivity) k
    have h1 : t ^ k ≤ ((k ! : ℝ) / (c / 2) ^ k) * Real.exp (c / 2 * t) := by
      rw [mul_pow] at hle
      have hfac : (0 : ℝ) < (k ! : ℝ) := by positivity
      have hcpow : (0 : ℝ) < (c / 2) ^ k := by positivity
      have h2 := (div_le_iff₀ hfac).mp hle
      have h3 : t ^ k * (c / 2) ^ k ≤ Real.exp (c / 2 * t) * (k ! : ℝ) := by linarith
      calc t ^ k = (t ^ k * (c / 2) ^ k) / (c / 2) ^ k := by field_simp [hcpow.ne']
        _ ≤ (Real.exp (c / 2 * t) * (k ! : ℝ)) / (c / 2) ^ k :=
            div_le_div_of_nonneg_right h3 hcpow.le
        _ = ((k ! : ℝ) / (c / 2) ^ k) * Real.exp (c / 2 * t) := by ring
    calc t ^ k * Real.exp (-c * t)
        ≤ (((k ! : ℝ) / (c / 2) ^ k) * Real.exp (c / 2 * t)) * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = ((k ! : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- For `c > 0` and `k : ℕ`, `∫ t in Ioi 0, t ^ k * exp (-c * t) = k ! / c ^ (k + 1)`. -/
private lemma integral_pow_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-c * t)) = (k ! : ℝ) / c ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ)) (b := c)
    zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k]) hc
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-c * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ (k : ℝ) * Real.exp (-c * t ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_natCast, Real.rpow_one]
  rw [hcongr, h]
  simp only [div_one, mul_one, Real.Gamma_nat_eq_factorial]
  rw [Real.rpow_neg hc.le, ← Nat.cast_add_one, Real.rpow_natCast, div_eq_inv_mul]

/-- Fermi–Dirac moment integral: for `n ≥ 1`, `r ≥ 1`,
`∫ t in Ioi 0, t ^ (2 * r - 1) / (exp (2 * n * t) + 1) =
  (-1) ^ (r - 1) * (1 - 1 / 2 ^ (2 * r - 1)) * π ^ (2 * r) * B_{2r} /
    (2 * (2 * r) * n ^ (2 * r))`. -/
private lemma integral_fermi_dirac_moment {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) =
      (-1 : ℝ) ^ (r - 1) * (1 - 1 / (2 : ℝ) ^ (2 * r - 1)) * Real.pi ^ (2 * r) *
        ((bernoulli (2 * r) : ℚ) : ℝ) / (2 * (2 * (r : ℝ)) * (n : ℝ) ^ (2 * r)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  -- Expand `1 / (exp (2nt) + 1) = ∑' m, (-1)^m * exp (-2(m+1)nt)` and integrate term-by-term
  let term (m : ℕ) (t : ℝ) : ℝ :=
    (-1 : ℝ) ^ m * (t ^ (2 * r - 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ)) * t))
  have hint_pos : ∀ m : ℕ,
      IntegrableOn (fun t : ℝ => t ^ (2 * r - 1) *
        Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ)) * t)) (Ioi 0) :=
    fun m => integrableOn_pow_mul_exp_neg_Ioi (by positivity) (2 * r - 1)
  have hterm_int : ∀ m : ℕ, IntegrableOn (term m) (Ioi 0) := fun m => (hint_pos m).const_mul _
  have hterm_val : ∀ m : ℕ, (∫ t in Ioi (0 : ℝ), term m t) =
      (-1 : ℝ) ^ m * ((Nat.factorial (2 * r - 1) : ℝ) /
        (2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (2 * r)) := by
    intro m
    have hc : 0 < 2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
    dsimp only [term]
    rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi hc (2 * r - 1),
      show (2 * r - 1) + 1 = 2 * r by omega]
  -- Dominated convergence for partial sums `∑ m ∈ range K, term m t`
  have hpartial : ∀ (K : ℕ) (t : ℝ), 0 < t →
      ∑ m ∈ Finset.range K, term m t =
        (t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) *
          (1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K) := by
    intro K t ht
    have hq : ∀ m : ℕ, term m t =
        t ^ (2 * r - 1) * Real.exp (-(2 * (n : ℝ) * t)) *
          (-Real.exp (-(2 * (n : ℝ) * t))) ^ m := by
      intro m
      dsimp only [term]
      rw [neg_pow (Real.exp _), ← Real.exp_nat_mul]
      have harg : -(2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ)) * t =
          -(2 * (n : ℝ) * t) + (m : ℝ) * (-(2 * (n : ℝ) * t)) := by push_cast; ring
      rw [harg, Real.exp_add]
      ring
    simp_rw [hq, ← Finset.mul_sum]
    have hgs := geom_sum_mul_neg (-Real.exp (-(2 * (n : ℝ) * t))) K
    have hden : Real.exp (2 * (n : ℝ) * t) + 1 ≠ 0 := by positivity
    have h1 : 1 - (-Real.exp (-(2 * (n : ℝ) * t))) =
        Real.exp (-(2 * (n : ℝ) * t)) * (Real.exp (2 * (n : ℝ) * t) + 1) := by
      rw [sub_neg_eq_add, mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_comm]
    have hden' : 1 - (-Real.exp (-(2 * (n : ℝ) * t))) ≠ 0 := by rw [h1]; positivity
    have hsum_eq : ∑ m ∈ Finset.range K, (-Real.exp (-(2 * (n : ℝ) * t))) ^ m =
        (1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K) / (1 - (-Real.exp (-(2 * (n : ℝ) * t)))) :=
      eq_div_of_mul_eq hden' hgs
    rw [hsum_eq, h1]
    have hexp : Real.exp (-(2 * (n : ℝ) * t)) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp, hden]
  have hbound : IntegrableOn (fun t : ℝ => 2 * (t ^ (2 * r - 1) *
      Real.exp (-(2 * (n : ℝ)) * t))) (Ioi 0) := by
    have h := (hint_pos 0).const_mul 2
    have heq : (fun t : ℝ => 2 * (t ^ (2 * r - 1) * Real.exp (-(2 * (n : ℝ)) * t))) =
        fun t => 2 * (t ^ (2 * r - 1) *
          Real.exp (-(2 * ((0 + 1 : ℕ) : ℝ) * (n : ℝ)) * t)) := by
      ext t; simp
    rw [heq]
    exact h
  have hlim_int : Tendsto (fun K : ℕ => ∫ t in Ioi (0 : ℝ), ∑ m ∈ Finset.range K, term m t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => 2 * (t ^ (2 * r - 1) * Real.exp (-(2 * (n : ℝ)) * t)))
      (fun K => (integrableOn_finset_sum _ fun m _ => hterm_int m).aestronglyMeasurable)
      hbound ?_ ?_
    · intro K
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hpartial K t ht, Real.norm_eq_abs, abs_mul]
      have ht_pos : 0 < t := ht
      have hexp_lt : Real.exp (-(2 * (n : ℝ) * t)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1 : |1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K| ≤ 2 := by
        calc |1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K|
            ≤ |1| + |(-Real.exp (-(2 * (n : ℝ) * t))) ^ K| := abs_sub _ _
          _ = 1 + Real.exp (-(2 * (n : ℝ) * t)) ^ K := by
              rw [abs_one, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 + 1 := by linarith [pow_le_one₀ (Real.exp_pos _).le hexp_lt.le (n := K)]
          _ = 2 := by norm_num
      have h2 : |t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)| ≤
          t ^ (2 * r - 1) * Real.exp (-(2 * (n : ℝ)) * t) := by
        rw [abs_of_nonneg (by positivity)]
        have h3 : Real.exp (2 * (n : ℝ) * t) ≤ Real.exp (2 * (n : ℝ) * t) + 1 := by linarith
        calc t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)
            ≤ t ^ (2 * r - 1) / Real.exp (2 * (n : ℝ) * t) :=
              div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) h3
          _ = t ^ (2 * r - 1) * Real.exp (-(2 * (n : ℝ)) * t) := by
              rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      nlinarith [abs_nonneg (1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K),
        abs_nonneg (t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hq_norm : ‖-Real.exp (-(2 * (n : ℝ) * t))‖ < 1 := by
        rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
        nlinarith
      have hlim_q :
          Tendsto (fun K : ℕ => 1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm)
      have hlim_t : Tendsto (fun K : ℕ =>
          t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1) *
            (1 - (-Real.exp (-(2 * (n : ℝ) * t))) ^ K)) atTop
          (𝓝 (t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1))) := by
        simpa using tendsto_const_nhds.mul hlim_q
      exact hlim_t.congr (fun K => (hpartial K t ht).symm)
  -- Evaluate the alternating zeta series `∑' m, (-1)^m / (m + 1)^(2r)`
  have hzeta := hasSum_zeta_nat (k := r) (by omega)
  have hsumm_z : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * r)) :=
    (summable_nat_add_iff 1).mpr hzeta.summable
  have hzeta_shift : HasSum (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * r))
      ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
        ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ)) := by
    rw [← hasSum_nat_add_iff' 1] at hzeta
    simpa [zero_pow (show 2 * r ≠ 0 by omega)] using hzeta
  have halt_zeta : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ (2 * r))
      ((1 - 1 / (2 : ℝ) ^ (2 * r - 1)) *
        ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
          ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ))) := by
    have hsumm_alt : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ (2 * r)) := by
      refine Summable.of_norm ?_
      refine hsumm_z.congr fun m => ?_
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]
    have heven : HasSum (fun k : ℕ => 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r))
        ((1 / (2 : ℝ) ^ (2 * r)) *
          ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
            ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ))) := by
      have h1 := hzeta_shift.mul_left (1 / (2 : ℝ) ^ (2 * r))
      refine h1.congr_fun fun k => ?_
      have : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, mul_pow, one_div_mul_one_div]
    have hsplit_z :
        (∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * r)) +
          (∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r)) =
        ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * r) :=
      tsum_even_add_odd (f := fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * r))
        (hsumm_z.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega))
        (hsumm_z.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega))
    have hsplit_a :
        (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * r)) +
          (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r)) =
        ∑' m : ℕ, (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ (2 * r) :=
      tsum_even_add_odd (f := fun m : ℕ => (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ (2 * r))
        (hsumm_alt.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega))
        (hsumm_alt.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega))
    have ha_even : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * r)) =
        ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * r) := by
      refine tsum_congr fun k => by rw [pow_mul, neg_one_sq, one_pow]
    have ha_odd : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r)) =
        -(∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r)) := by
      rw [← tsum_neg]
      refine tsum_congr fun k => by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]
    have hsum_val : (∑' m : ℕ, (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ (2 * r)) =
        (1 - 1 / (2 : ℝ) ^ (2 * r - 1)) *
          ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
            ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ)) := by
      have hz_eq := hzeta_shift.tsum_eq
      have he_eq := heven.tsum_eq
      have hpow2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
        have h1 : 2 * r = (2 * r - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      rw [← hsplit_a, ha_even, ha_odd]
      have hsub : (∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * r)) -
          (∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r)) =
          (∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * r)) -
          2 * (∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (2 * r)) := by
        linarith [hsplit_z]
      rw [← sub_eq_add_neg, hsub, hz_eq, he_eq]
      have h2ne : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
      rw [hpow2]
      field_simp [h2ne]
    rw [← hsum_val]
    exact hsumm_alt.hasSum
  have hseries : HasSum (fun m : ℕ => ∫ t in Ioi (0 : ℝ), term m t)
      (((Nat.factorial (2 * r - 1) : ℝ) / (2 * (n : ℝ)) ^ (2 * r)) *
        ((1 - 1 / (2 : ℝ) ^ (2 * r - 1)) *
          ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
            ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ)))) := by
    have h1 := halt_zeta.mul_left ((Nat.factorial (2 * r - 1) : ℝ) / (2 * (n : ℝ)) ^ (2 * r))
    refine h1.congr_fun fun m => ?_
    rw [hterm_val m]
    have hmul : (2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (2 * r) =
        (2 * (n : ℝ)) ^ (2 * r) * ((m + 1 : ℕ) : ℝ) ^ (2 * r) := by
      rw [← mul_pow]; congr 1; ring
    rw [hmul]
    ring
  have hlim_sum : Tendsto (fun K : ℕ => ∫ t in Ioi (0 : ℝ), ∑ m ∈ Finset.range K, term m t)
      atTop (𝓝 (((Nat.factorial (2 * r - 1) : ℝ) / (2 * (n : ℝ)) ^ (2 * r)) *
        ((1 - 1 / (2 : ℝ) ^ (2 * r - 1)) *
          ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
            ((bernoulli (2 * r) : ℚ) : ℝ) / (Nat.factorial (2 * r) : ℝ))))) := by
    have h := hseries.tendsto_sum_nat
    refine h.congr fun K => ?_
    rw [setIntegral_finset_sum _ fun m _ => hterm_int m]
  have heq := tendsto_nhds_unique hlim_int hlim_sum
  rw [heq]
  have hfac : (Nat.factorial (2 * r) : ℝ) = (2 * (r : ℝ)) * (Nat.factorial (2 * r - 1) : ℝ) := by
    have h1 : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast
    have : ((2 * r - 1 : ℕ) : ℝ) + 1 = 2 * (r : ℝ) := by
      have : (2 * r - 1 : ℕ) + 1 = 2 * r := by omega
      exact_mod_cast this
    rw [this]
  have hpow2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
    have h1 : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hsign : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r - 1) := by
    have h1 : r + 1 = (r - 1) + 2 := by omega
    rw [h1, pow_add, neg_one_sq, mul_one]
  have hfac_ne : (Nat.factorial (2 * r - 1) : ℝ) ≠ 0 := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h2ne : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
  rw [hfac, hsign, mul_pow, hpow2]
  field_simp [hfac_ne, hr_ne, h2ne, hn_pos.ne']

/-! ### Part 3: Exact integral representation of `watsonCosSum n ν` -/

/-- Orthogonality of cosines of `n`-th roots of unity: for `1 ≤ ν ≤ n - 1`,
`∑ l ∈ Icc 1 (n - 1), cos (2 * π * ν * l / n) = -1`. -/
private lemma sum_cos_roots_of_unity {n ν : ℕ} (hn : 2 ≤ n) (hνpos : 1 ≤ ν) (hνmax : ν ≤ n - 1) :
    ∑ l ∈ Finset.Icc 1 (n - 1), Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) = -1 := by
  let ω : ℂ := Complex.exp (((2 * Real.pi * (ν : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_ne : ω ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have h1 : (ν : ℝ) / (n : ℝ) = (k : ℝ) := by
      have h2 : ((2 * Real.pi * (ν : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        convert hk using 1; push_cast; ring
      have h3 := congrArg Complex.im h2
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero] at h3
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      apply mul_left_cancel₀ h2pi
      have : 2 * Real.pi * ((ν : ℝ) / (n : ℝ)) = 2 * Real.pi * (ν : ℝ) / (n : ℝ) := by ring
      linarith
    have hpos : 0 < (ν : ℝ) / (n : ℝ) :=
      div_pos (by exact_mod_cast hνpos) (by exact_mod_cast (show 0 < n by omega))
    have hlt : (ν : ℝ) / (n : ℝ) < 1 :=
      (div_lt_one (by exact_mod_cast (show 0 < n by omega))).mpr
        (by exact_mod_cast (show ν < n by omega))
    have hk0 : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    omega
  have hωn : ω ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have harg : (n : ℂ) * (((2 * Real.pi * (ν : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (ν : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; field_simp [hn_ne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom : ∑ l ∈ Finset.range n, ω ^ l = 0 := by
    have h := geom_sum_mul ω n
    rw [hωn, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hω_ne)
  have hre := congrArg Complex.re hgeom
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)] at hre
  have h0 : (ω ^ 0).re = 1 := by simp
  have hterm : ∀ l : ℕ, (ω ^ l).re = Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) := by
    intro l
    rw [← Complex.exp_nat_mul]
    have harg : (l : ℂ) * (((2 * Real.pi * (ν : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  simp_rw [h0, hterm] at hre
  linarith

/-- Pointwise finite algebraic identity for the Watson integrand on `u > 0`. -/
private lemma watson_integrand_finite_decomp {n ν : ℕ} (hn : 2 ≤ n) (hνpos : 1 ≤ ν)
    (hνmax : ν ≤ n - 1) {u : ℝ} (hu : 0 < u) :
    (1 / (Real.exp ((n : ℝ) * u) + 1)) *
        (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) =
      -(∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
            ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u))))) := by
  set a : ℝ := Real.pi * (ν : ℝ) / (n : ℝ)
  have h2a : 2 * a = 2 * Real.pi * (ν : ℝ) / (n : ℝ) := by simp only [a]; ring
  -- Step 1: `sinh u / (cosh u - cos (2a))`
  -- `= (1 + e^(-nu) + 2 ∑_{l=1}^{n-1} e^(-lu) cos(2la)) / (1 - e^(-nu))`
  let q : ℂ := Complex.exp (-(u : ℂ) + ((2 * a : ℝ) : ℂ) * Complex.I)
  have hq_norm : ‖q‖ = Real.exp (-u) := by
    dsimp only [q]
    rw [Complex.norm_exp]
    simp
  have hq_ne : 1 - q ≠ 0 := by
    intro h
    have hq1 : q = 1 := (sub_eq_zero.mp h).symm
    have : ‖q‖ = 1 := by rw [hq1]; simp
    rw [hq_norm] at this
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]
  have hqn : q ^ n = (Real.exp (-(n : ℝ) * u) : ℂ) := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (-(u : ℂ) + ((2 * a : ℝ) : ℂ) * Complex.I) =
        (-(n : ℝ) * u : ℝ) + ((ν : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [a]
      push_cast
      field_simp [hn_ne]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
      Complex.ofReal_exp]
  have hfrac_re : ((1 + q) / (1 - q)).re =
      Real.sinh u / (Real.cosh u - Real.cos (2 * a)) := by
    have hqbar : starRingEnd ℂ q = Complex.exp (-(u : ℂ) - ((2 * a : ℝ) : ℂ) * Complex.I) := by
      dsimp only [q]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hqq : q * starRingEnd ℂ q = (Real.exp (-2 * u) : ℂ) := by
      rw [hqbar]
      dsimp only [q]
      rw [← Complex.exp_add, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have h1 : (1 - q) * (1 - starRingEnd ℂ q) =
        ((2 * Real.exp (-u) * (Real.cosh u - Real.cos (2 * a)) : ℝ) : ℂ) := by
      have hqadd : q + starRingEnd ℂ q = ((2 * Real.exp (-u) * Real.cos (2 * a) : ℝ) : ℂ) := by
        rw [hqbar]
        dsimp only [q]
        rw [Complex.exp_add, sub_eq_add_neg, Complex.exp_add, ← mul_add, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
          Complex.sin_neg, ← Complex.ofReal_cos]
        push_cast; ring
      have hcosh : (2 * Real.exp (-u) * Real.cosh u : ℝ) = 1 + Real.exp (-2 * u) := by
        rw [Real.cosh_eq]
        have : Real.exp (-u) * Real.exp u = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      calc (1 - q) * (1 - starRingEnd ℂ q)
          = 1 + q * starRingEnd ℂ q - (q + starRingEnd ℂ q) := by ring
        _ = ((1 + Real.exp (-2 * u) - 2 * Real.exp (-u) * Real.cos (2 * a) : ℝ) : ℂ) := by
            rw [hqq, hqadd]; push_cast; ring
        _ = ((2 * Real.exp (-u) * (Real.cosh u - Real.cos (2 * a)) : ℝ) : ℂ) := by
            congr 1; linarith
    have hnum : ((1 + q) * (1 - starRingEnd ℂ q)).re = 2 * Real.exp (-u) * Real.sinh u := by
      have hsub_im : (q - starRingEnd ℂ q).re = 0 := by simp
      have hsinh : 2 * Real.exp (-u) * Real.sinh u = 1 - Real.exp (-2 * u) := by
        rw [Real.sinh_eq]
        have : Real.exp (-u) * Real.exp u = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hmul : (1 + q) * (1 - starRingEnd ℂ q) =
          1 - q * starRingEnd ℂ q + (q - starRingEnd ℂ q) := by ring
      rw [hmul, Complex.add_re, hsub_im, add_zero, hqq, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, ← hsinh]
    have hbar_ne : 1 - starRingEnd ℂ q ≠ 0 := by
      intro h; apply hq_ne
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have hdiv : (1 + q) / (1 - q) =
        ((1 + q) * (1 - starRingEnd ℂ q)) /
          ((2 * Real.exp (-u) * (Real.cosh u - Real.cos (2 * a)) : ℝ) : ℂ) := by
      rw [← h1, mul_div_mul_right _ _ hbar_ne]
    rw [hdiv, Complex.div_ofReal_re, hnum]
    have hexp_ne : Real.exp (-u) ≠ 0 := Real.exp_ne_zero _
    have hden_ne : Real.cosh u - Real.cos (2 * a) ≠ 0 := by
      have h1 : 1 < Real.cosh u := by
        rw [Real.cosh_eq]
        have ha' := Real.add_one_lt_exp hu.ne'
        have hb' := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
        linarith
      linarith [Real.cos_le_one (2 * a)]
    field_simp [hexp_ne, hden_ne]
  -- Expand `(1 + q) / (1 - q)` using `geom_sum_mul_neg`
  have h1q : (1 + q) / (1 - q) =
      (1 + q ^ n + 2 * ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) / (1 - q ^ n) := by
    have hden_n : 1 - q ^ n ≠ 0 := by
      rw [hqn, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      have hlt : Real.exp (-(n : ℝ) * u) < 1 := Real.exp_lt_one_iff.mpr (by
        have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        nlinarith)
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne')
    have hgs := geom_sum_mul_neg q n
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero] at hgs
    have h2 : (1 + q) * (1 + ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q) =
        (1 + q ^ n + 2 * ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q) := by
      have h3 : (1 + q) * ((1 + ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q)) =
          (1 + q) * (1 - q ^ n) := by rw [hgs]
      have h4 : (∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q) = q - q ^ n := by
        linear_combination hgs
      linear_combination (1 + q) * hgs - 2 * h4
    have h5 : (1 + q) * (1 - q ^ n) =
        (1 + q ^ n + 2 * ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q) := by
      calc (1 + q) * (1 - q ^ n)
          = (1 + q) * ((1 + ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q)) := by rw [hgs]
        _ = (1 + q ^ n + 2 * ∑ l ∈ Finset.Icc 1 (n - 1), q ^ l) * (1 - q) := by
            linear_combination h2
    exact (div_eq_div_iff hq_ne hden_n).mpr h5
  have hsinh_eq : Real.sinh u / (Real.cosh u - Real.cos (2 * a)) =
      (1 + Real.exp (-(n : ℝ) * u) +
        2 * ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.exp (-(l : ℝ) * u) * Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))) /
        (1 - Real.exp (-(n : ℝ) * u)) := by
    rw [← hfrac_re, h1q, hqn, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.div_ofReal_re]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    have harg : (l : ℂ) * (-(u : ℂ) + ((2 * a : ℝ) : ℂ) * Complex.I) =
        ((-(l : ℝ) * u : ℝ) : ℂ) +
          ((2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [a]; push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
      add_zero]
  -- Pair `l` and `n - l` and use `∑ cos = -1`
  have hpair : 2 * ∑ l ∈ Finset.Icc 1 (n - 1),
      Real.exp (-(l : ℝ) * u) * Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          (Real.exp (-(l : ℝ) * u) + Real.exp (-((n - l : ℕ) : ℝ) * u)) := by
    have href : ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * Real.exp (-((n - l : ℕ) : ℝ) * u) =
        ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * Real.exp (-(l : ℝ) * u) := by
      refine Finset.sum_bij (fun l _ => n - l) (fun l hl => ?_) (fun a ha b hb h => ?_)
        (fun l hl => ?_) (fun l hl => ?_)
      · simp only [Finset.mem_Icc] at hl ⊢; omega
      · simp only [Finset.mem_Icc] at ha hb; omega
      · simp only [Finset.mem_Icc] at hl
        exact ⟨n - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Finset.mem_Icc] at hl
        have hsub : n - (n - l) = l := by omega
        have hcos : Real.cos (2 * Real.pi * (ν : ℝ) * ((n - l : ℕ) : ℝ) / (n : ℝ)) =
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) := by
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hle : l ≤ n := by omega
          have h1 : 2 * Real.pi * (ν : ℝ) * ((n - l : ℕ) : ℝ) / (n : ℝ) =
              -(2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) + (ν : ℕ) * (2 * Real.pi) := by
            rw [Nat.cast_sub hle]; field_simp [hn_ne]; ring
          rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
        rw [hcos]
    simp_rw [mul_add, Finset.sum_add_distrib, href]
    rw [two_mul]
    congr 1 <;> (refine Finset.sum_congr rfl fun l _ => mul_comm _ _)
  have hcos_sum := sum_cos_roots_of_unity hn hνpos hνmax
  have hnum : 1 + Real.exp (-(n : ℝ) * u) +
      2 * ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.exp (-(l : ℝ) * u) * Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) =
      -(∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)))) := by
    rw [hpair]
    have h1 : 1 + Real.exp (-(n : ℝ) * u) =
        -(∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 + Real.exp (-(n : ℝ) * u))) := by
      rw [← Finset.sum_mul, hcos_sum]; ring
    rw [h1, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hle : l ≤ n := by simp only [Finset.mem_Icc] at hl; omega
    have hexp : Real.exp (-(l : ℝ) * u) * Real.exp (-((n - l : ℕ) : ℝ) * u) =
        Real.exp (-(n : ℝ) * u) := by
      rw [← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hle]; ring
    have hfac : (1 + Real.exp (-(n : ℝ) * u)) -
        (Real.exp (-(l : ℝ) * u) + Real.exp (-((n - l : ℕ) : ℝ) * u)) =
        (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) := by
      linarith [hexp]
    rw [← mul_sub, hfac]
  rw [← h2a, hsinh_eq, hnum, neg_div, mul_neg, one_div_mul_eq_div, div_div,
    mul_comm (1 - Real.exp (-(n : ℝ) * u)), Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_div_assoc]

/-- Alternating cosecant series for `0 < x < 1`:
`∑' m : ℕ, (1 / (2 * m + x) + 1 / (2 * m + 1 - x) - 1 / (2 * m + 1 + x) - 1 / (2 * m + 2 - x)) =
  π / sin (π * x)`. -/
private lemma tsum_alternating_csc {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun m : ℕ =>
      1 / (2 * (m : ℝ) + x) + 1 / (2 * (m : ℝ) + 1 - x) -
      1 / (2 * (m : ℝ) + 1 + x) - 1 / (2 * (m : ℝ) + 2 - x))
      (Real.pi / Real.sin (Real.pi * x)) := by
  have hx2_0 : 0 < x / 2 := by linarith
  have hx2_1 : x / 2 < 1 := by linarith
  have h1x2_0 : 0 < (1 - x) / 2 := by linarith
  have h1x2_1 : (1 - x) / 2 < 1 := by linarith
  have hcot_real : ∀ y : ℝ, 0 < y → y < 1 →
      HasSum (fun m : ℕ => 1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y))
        (Real.pi * Real.cot (Real.pi * y)) := by
    intro y hy0 hy1
    have hyZ : (y : ℂ) ∈ Complex.integerComplement := by
      rintro ⟨k, hk⟩
      have hk' : y = (k : ℝ) := by exact_mod_cast hk.symm
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
      have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
    have hrep := cot_series_rep' hyZ
    have hsumm_c := summable_cotTerm hyZ
    -- `hrep` is `π * cot (π * y) - 1 / y = ∑' m, (1/(y - (m+1)) + 1/(y + (m+1)))`
    have hre' : Real.pi * Real.cot (Real.pi * y) - 1 / y =
        ∑' m : ℕ, (1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1))) := by
      have h1 := congrArg Complex.re hrep
      rw [Complex.sub_re, Complex.re_tsum hsumm_c] at h1
      have hlhs : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (y : ℂ))).re =
          Real.pi * Real.cot (Real.pi * y) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_cot, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1y : (1 / (y : ℂ)).re = 1 / y := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hlhs, h1y] at h1
      rw [h1]
      refine tsum_congr fun m => ?_
      dsimp only [cotTerm]
      have : (1 / ((y : ℂ) - ((m : ℂ) + 1)) + 1 / ((y : ℂ) + ((m : ℂ) + 1))) =
          ((1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hsumm_r : Summable (fun m : ℕ => 1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y)) := by
      have hbase : Summable (fun m : ℕ => 2 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((summable_nat_add_iff 1).mpr
          ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).mul_left 2
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded hbase fun m => ?_
      have h1 : 0 < ((m + 1 : ℕ) : ℝ) + y := by positivity
      have h2 : 0 < ((m + 1 : ℕ) : ℝ) + 1 - y := by linarith
      have hsub : 1 / (((m + 1 : ℕ) : ℝ) + y) - 1 / (((m + 1 : ℕ) : ℝ) + 1 - y) =
          (1 - 2 * y) / ((((m + 1 : ℕ) : ℝ) + y) * (((m + 1 : ℕ) : ℝ) + 1 - y)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos h1 h2)]
      have hnum : |1 - 2 * y| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hden : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤
          (((m + 1 : ℕ) : ℝ) + y) * (((m + 1 : ℕ) : ℝ) + 1 - y) := by
        nlinarith
      calc |1 - 2 * y| / ((((m + 1 : ℕ) : ℝ) + y) * (((m + 1 : ℕ) : ℝ) + 1 - y))
          ≤ 2 / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
            exact div_le_div₀ (by norm_num) hnum (by positivity) hden
        _ = 2 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    have hshift : (∑' m : ℕ, (1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y))) =
        1 / y + ∑' m : ℕ, (1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1))) := by
      have htele : ∀ K : ℕ,
          ∑ m ∈ Finset.range (K + 1), (1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y)) =
          1 / y + (∑ m ∈ Finset.range K, (1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1)))) -
            1 / ((K : ℝ) + 1 - y) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          push_cast
          have h1 : 1 / (y - ((K : ℝ) + 1)) = -(1 / ((K : ℝ) + 1 - y)) := by
            rw [← div_neg]; congr 1; ring
          rw [h1]
          ring
      have hlim1 : Tendsto (fun K : ℕ =>
          ∑ m ∈ Finset.range (K + 1), (1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y))) atTop
          (𝓝 (∑' m : ℕ, (1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y)))) :=
        (hsumm_r.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have hsumm_cot_r :
          Summable (fun m : ℕ => 1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1))) := by
        have h1 := Complex.reCLM.summable hsumm_c
        refine h1.congr fun m => ?_
        dsimp only [cotTerm]
        have : (1 / ((y : ℂ) - ((m : ℂ) + 1)) + 1 / ((y : ℂ) + ((m : ℂ) + 1))) =
            ((1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [Complex.reCLM_apply, this, Complex.ofReal_re]
      have hlim_inv : Tendsto (fun K : ℕ => 1 / ((K : ℝ) + 1 - y)) atTop (𝓝 0) := by
        have hinf : Tendsto (fun K : ℕ => (K : ℝ) + (1 - y)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [one_div, add_sub_assoc] using
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hinf
      have hlim2 : Tendsto (fun K : ℕ =>
          1 / y + (∑ m ∈ Finset.range K, (1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1)))) -
            1 / ((K : ℝ) + 1 - y)) atTop
          (𝓝 (1 / y + ∑' m : ℕ, (1 / (y - ((m : ℝ) + 1)) + 1 / (y + ((m : ℝ) + 1))))) := by
        simpa using (tendsto_const_nhds.add hsumm_cot_r.hasSum.tendsto_sum_nat).sub hlim_inv
      exact tendsto_nhds_unique (hlim1.congr htele) hlim2
    have hval : (∑' m : ℕ, (1 / ((m : ℝ) + y) - 1 / ((m : ℝ) + 1 - y))) =
        Real.pi * Real.cot (Real.pi * y) := by linarith [hre', hshift]
    rw [← hval]
    exact hsumm_r.hasSum
  have h1 := (hcot_real (x / 2) hx2_0 hx2_1).mul_left (1 / 2 : ℝ)
  have h2 := (hcot_real ((1 - x) / 2) h1x2_0 h1x2_1).mul_left (1 / 2 : ℝ)
  have hadd := h1.add h2
  have htrig : (1 / 2 : ℝ) * (Real.pi * Real.cot (Real.pi * (x / 2))) +
      (1 / 2 : ℝ) * (Real.pi * Real.cot (Real.pi * ((1 - x) / 2))) =
      Real.pi / Real.sin (Real.pi * x) := by
    have h1' : Real.pi * ((1 - x) / 2) = Real.pi / 2 - Real.pi * x / 2 := by ring
    have h2' : Real.pi * (x / 2) = Real.pi * x / 2 := by ring
    rw [h1', h2', Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hs : Real.sin (Real.pi * x / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).ne'
    have hc : Real.cos (Real.pi * x / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
    have hsin2 : Real.sin (Real.pi * x) =
        2 * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) := by
      have := Real.sin_two_mul (Real.pi * x / 2)
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using this
    rw [hsin2]
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
    field_simp [hs, hc]
    nlinarith [hpyth]
  rw [htrig] at hadd
  refine hadd.congr_fun fun m => ?_
  have hd1 : 2 * (m : ℝ) + x ≠ 0 := by linarith
  have hd2 : 2 * (m : ℝ) + 1 - x ≠ 0 := by linarith
  have hd3 : 2 * (m : ℝ) + 1 + x ≠ 0 := by linarith
  have hd4 : 2 * (m : ℝ) + 2 - x ≠ 0 := by linarith
  have h1' : (m : ℝ) + x / 2 = (2 * (m : ℝ) + x) / 2 := by ring
  have h2' : (m : ℝ) + 1 - x / 2 = (2 * (m : ℝ) + 2 - x) / 2 := by ring
  have h3' : (m : ℝ) + (1 - x) / 2 = (2 * (m : ℝ) + 1 - x) / 2 := by ring
  have h4' : (m : ℝ) + 1 - (1 - x) / 2 = (2 * (m : ℝ) + 1 + x) / 2 := by ring
  rw [h1', h2', h3', h4']
  field_simp [hd1, hd2, hd3, hd4]
  ring

/-- Block-grouped Fourier series of `-log (2 * sin (π * ν / n))`:
`∑' q : ℕ, ∑ l ∈ Icc 1 n, cos (2 * π * ν * l / n) / (q * n + l) = -log (2 * sin (π * ν / n))`. -/
private lemma hasSum_block_cos_div {n ν : ℕ} (hn : 2 ≤ n) (hνpos : 1 ≤ ν) (hνmax : ν ≤ n - 1) :
    HasSum (fun q : ℕ => ∑ l ∈ Finset.Icc 1 n,
      Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ)))
      (-Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcos_full :
      ∑ l ∈ Finset.Icc 1 n, Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) = 0 := by
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hn_cos : Real.cos (2 * Real.pi * (ν : ℝ) * (n : ℝ) / (n : ℝ)) = 1 := by
      have : 2 * Real.pi * (ν : ℝ) * (n : ℝ) / (n : ℝ) = (ν : ℕ) * (2 * Real.pi) := by
        field_simp [hn_pos.ne']
      rw [this, Real.cos_nat_mul_two_pi]
    rw [hn_cos, sum_cos_roots_of_unity hn hνpos hνmax]
    ring
  -- For `0 < r < 1`:
  -- `∑' k : ℕ, r^(k+1) * cos(2πν(k+1)/n) / (k+1) = -1/2 * log(1 - 2r cos(2πν/n) + r^2)`
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  have hblock_bound : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ q : ℕ,
      |∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ))| ≤
      4 * (n : ℝ) / ((q : ℝ) + 1) ^ 2 := by
    intro r hr0 hr1 q
    by_cases hq : q = 0
    · subst hq
      simp only [Nat.cast_zero, zero_mul, zero_add]
      calc |∑ l ∈ Finset.Icc 1 n, r ^ l *
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / (l : ℝ)|
          ≤ ∑ l ∈ Finset.Icc 1 n, |r ^ l *
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / (l : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Finset.Icc 1 n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
            rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hr0,
              abs_of_pos (show (0 : ℝ) < (l : ℝ) by linarith)]
            have h1 : r ^ l ≤ 1 := pow_le_one₀ hr0 hr1
            have h2 : |Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))| ≤ 1 :=
              Real.abs_cos_le_one _
            have h3 : r ^ l * |Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))| ≤ (l : ℝ) := by
              nlinarith [abs_nonneg (Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)))]
            exact (div_le_one (show (0 : ℝ) < (l : ℝ) by linarith)).mpr h3
        _ = (n : ℝ) := by simp
        _ ≤ 4 * (n : ℝ) / (1 : ℝ) ^ 2 := by norm_num; linarith
    · -- For `q ≥ 1`, subtract `r^(q*n) / (q*n) * ∑ cos = 0`!
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq)
      have hzero : ∑ l ∈ Finset.Icc 1 n,
          (r ^ (q * n) / ((q : ℝ) * (n : ℝ))) *
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) = 0 := by
        rw [← Finset.mul_sum, hcos_full, mul_zero]
      have hsub : (∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ))) =
          ∑ l ∈ Finset.Icc 1 n,
            (r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) -
              r ^ (q * n) / ((q : ℝ) * (n : ℝ))) *
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) := by
        have h := sub_zero (∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ)))
        rw [← h, ← hzero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsub]
      -- Bound `|r^(qn+l)/(qn+l) - r^(qn)/(qn)| ≤ (1 - r^l) * r^(qn)/(qn) + l / (qn*(qn+l))`
      -- Split `r^(qn+l)/(qn+l) - r^(qn)/(qn)` into a `r^l` part and a denominator shift part:
      -- Wait: `r^(qn) * (1 - r^l)` is bounded by `l / (qn)` ONLY when `r` is near 1, actually:
      -- `r^m * (1 - r) ≤ 1 / (m + 1)` for ALL `r ∈ [0, 1]` and `m : ℕ`!
      have hr_bound : ∀ m : ℕ, r ^ m * (1 - r) ≤ 1 / ((m : ℝ) + 1) := by
        intro m
        have h1 : (m + 1 : ℝ) * (r ^ m * (1 - r)) ≤ 1 := by
          have hsum : ∑ j ∈ Finset.range (m + 1), r ^ j * (1 - r) = 1 - r ^ (m + 1) := by
            rw [← Finset.sum_mul, geom_sum_mul_neg]
          have hle : ∑ _j ∈ Finset.range (m + 1), r ^ m * (1 - r) ≤
              ∑ j ∈ Finset.range (m + 1), r ^ j * (1 - r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hjm) (by linarith)
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one] at hle
          rw [hsum] at hle
          linarith [pow_nonneg hr0 (m + 1)]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hterm_le : ∀ l ∈ Finset.Icc 1 n,
          |r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) -
            r ^ (q * n) / ((q : ℝ) * (n : ℝ))| ≤ 4 / ((q : ℝ) + 1) ^ 2 := by
        intro l hl
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
        have hln : (l : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hl).2
        have hqn_pos : 0 < (q : ℝ) * (n : ℝ) := by positivity
        have hqnl_pos : 0 < (q : ℝ) * (n : ℝ) + (l : ℝ) := by positivity
        have hdec : r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) ≤
            r ^ (q * n) / ((q : ℝ) * (n : ℝ)) := by
          have h1 : r ^ (q * n + l) ≤ r ^ (q * n) :=
            pow_le_pow_of_le_one hr0 hr1 (Nat.le_add_right _ _)
          exact div_le_div₀ (pow_nonneg hr0 _) h1 hqn_pos (by linarith)
        rw [abs_of_nonpos (sub_nonpos.mpr hdec), neg_sub]
        have hsplit : r ^ (q * n) / ((q : ℝ) * (n : ℝ)) -
            r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) =
            (r ^ (q * n) * (1 - r ^ l)) / ((q : ℝ) * (n : ℝ)) +
            r ^ (q * n + l) * (l : ℝ) / (((q : ℝ) * (n : ℝ)) * ((q : ℝ) * (n : ℝ) + (l : ℝ))) := by
          rw [pow_add]
          field_simp [hqn_pos.ne', hqnl_pos.ne']
          ring
        rw [hsplit]
        have hpart1 : r ^ (q * n) * (1 - r ^ l) / ((q : ℝ) * (n : ℝ)) ≤ 2 / ((q : ℝ) + 1) ^ 2 := by
          have h1rl : 1 - r ^ l ≤ (l : ℝ) * (1 - r) := by
            have hgs : 1 - r ^ l = (∑ j ∈ Finset.range l, r ^ j) * (1 - r) :=
              (geom_sum_mul_neg r l).symm
            rw [hgs]
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            calc ∑ j ∈ Finset.range l, r ^ j
                ≤ ∑ _j ∈ Finset.range l, (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ => pow_le_one₀ hr0 hr1
              _ = (l : ℝ) := by simp
          have h2 : r ^ (q * n) * (1 - r ^ l) ≤ (n : ℝ) / ((q : ℝ) * (n : ℝ) + 1) := by
            have hb := hr_bound (q * n)
            push_cast at hb
            calc r ^ (q * n) * (1 - r ^ l)
                ≤ r ^ (q * n) * ((l : ℝ) * (1 - r)) :=
                  mul_le_mul_of_nonneg_left h1rl (pow_nonneg hr0 _)
              _ = (l : ℝ) * (r ^ (q * n) * (1 - r)) := by ring
              _ ≤ (n : ℝ) * (1 / ((q : ℝ) * (n : ℝ) + 1)) := by
                  exact mul_le_mul hln hb (mul_nonneg (pow_nonneg hr0 _) (by linarith)) hn_pos.le
              _ = (n : ℝ) / ((q : ℝ) * (n : ℝ) + 1) := by ring
          have h3 : ((q : ℝ) + 1) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) * (n : ℝ) + 1)) := by
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith [sq_nonneg ((q : ℝ) - 1)]
          calc r ^ (q * n) * (1 - r ^ l) / ((q : ℝ) * (n : ℝ))
              ≤ ((n : ℝ) / ((q : ℝ) * (n : ℝ) + 1)) / ((q : ℝ) * (n : ℝ)) :=
                div_le_div_of_nonneg_right h2 hqn_pos.le
            _ = 1 / ((q : ℝ) * ((q : ℝ) * (n : ℝ) + 1)) := by
                field_simp [hn_pos.ne', hqn_pos.ne']
            _ ≤ 2 / ((q : ℝ) + 1) ^ 2 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
        have hpart2 : r ^ (q * n + l) * (l : ℝ) /
            (((q : ℝ) * (n : ℝ)) * ((q : ℝ) * (n : ℝ) + (l : ℝ))) ≤ 2 / ((q : ℝ) + 1) ^ 2 := by
          have h1 : r ^ (q * n + l) * (l : ℝ) ≤ (n : ℝ) := by
            have := pow_le_one₀ hr0 hr1 (n := q * n + l)
            nlinarith
          have h2 : (n : ℝ) * ((q : ℝ) + 1) ^ 2 ≤
              2 * (((q : ℝ) * (n : ℝ)) * ((q : ℝ) * (n : ℝ) + (l : ℝ))) := by
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
            have hq2 : ((q : ℝ) + 1) ^ 2 ≤ 2 * (q : ℝ) * ((q : ℝ) * (n : ℝ) + (l : ℝ)) := by
              nlinarith [sq_nonneg ((q : ℝ) - 1)]
            nlinarith
          calc r ^ (q * n + l) * (l : ℝ) /
                (((q : ℝ) * (n : ℝ)) * ((q : ℝ) * (n : ℝ) + (l : ℝ)))
              ≤ (n : ℝ) / (((q : ℝ) * (n : ℝ)) * ((q : ℝ) * (n : ℝ) + (l : ℝ))) :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ ≤ 2 / ((q : ℝ) + 1) ^ 2 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
        have hsum4 : 2 / ((q : ℝ) + 1) ^ 2 + 2 / ((q : ℝ) + 1) ^ 2 = 4 / ((q : ℝ) + 1) ^ 2 := by
          ring
        linarith
      calc |∑ l ∈ Finset.Icc 1 n,
              (r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) -
                r ^ (q * n) / ((q : ℝ) * (n : ℝ))) *
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))|
          ≤ ∑ l ∈ Finset.Icc 1 n,
              |(r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) -
                r ^ (q * n) / ((q : ℝ) * (n : ℝ))) *
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Finset.Icc 1 n, (4 / ((q : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum fun l hl => ?_
            rw [abs_mul]
            have h1 := hterm_le l hl
            have h2 := Real.abs_cos_le_one (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ))
            nlinarith [abs_nonneg (r ^ (q * n + l) / ((q : ℝ) * (n : ℝ) + (l : ℝ)) -
              r ^ (q * n) / ((q : ℝ) * (n : ℝ)))]
        _ = 4 * (n : ℝ) / ((q : ℝ) + 1) ^ 2 := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
  -- For `0 < r < 1`, evaluate the block sum via `Complex.hasSum_taylorSeries_neg_log`
  have hval_r : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' q : ℕ, ∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ))) =
      -Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) := by
    intro r hr0 hr1
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hlog := Complex.hasSum_taylorSeries_neg_log hz_norm
    -- `hlog : HasSum (fun k : ℕ => z ^ k / k) (-Complex.log (1 - z))`
    have hlog_re : HasSum (fun k : ℕ => (z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re)
        ((-Complex.log (1 - z)).re) := by
      have h1 := (Complex.reCLM.hasSum hlog)
      rw [← hasSum_nat_add_iff' 1] at h1
      simpa using h1
    have hterm_re : ∀ k : ℕ, (z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re =
        r ^ (k + 1) * Real.cos (θ * ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
      intro k
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        Complex.div_ofReal_re, Complex.re_ofReal_mul]
      have harg : (((k + 1 : ℕ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    have hlog_re_val : (-Complex.log (1 - z)).re =
        -Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) := by
      rw [Complex.neg_re, Complex.log_re]
      congr 1
      have h1z : ‖1 - z‖ = Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        congr 1
        dsimp only [z]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          mul_one, add_zero, zero_mul, Complex.sub_im, Complex.one_im, Complex.mul_im,
          Complex.add_im]
        have hpyth := Real.sin_sq_add_cos_sq θ
        nlinarith [hpyth]
      rw [h1z]
    rw [hlog_re_val] at hlog_re
    -- Group `hlog_re` into blocks of size `n`
    have hgroup : HasSum (fun q : ℕ => ∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ)))
        (-Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2))) := by
      have hmul_top : Tendsto (fun Q : ℕ => Q * n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨b, fun Q hQ => le_trans hQ (Nat.le_mul_of_pos_right Q (by omega))⟩
      have hlim := hlog_re.tendsto_sum_nat.comp hmul_top
      have hblock_eq : ∀ Q : ℕ,
          ∑ k ∈ Finset.range (Q * n), (z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re =
          ∑ q ∈ Finset.range Q, ∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
              ((q : ℝ) * (n : ℝ) + (l : ℝ)) := by
        intro Q
        induction Q with
        | zero => simp
        | succ Q ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
          congr 1
          refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun _ _ _ _ h => by omega)
            (fun l hl => ?_) (fun j hj => ?_)
          · simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_Icc] at hl
            exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · rw [hterm_re]
            have hidx : Q * n + j + 1 = Q * n + (j + 1) := by omega
            have hcast : ((Q * n + j + 1 : ℕ) : ℝ) = (Q : ℝ) * (n : ℝ) + ((j + 1 : ℕ) : ℝ) := by
              push_cast; ring
            have hcos : Real.cos (θ * ((Q * n + j + 1 : ℕ) : ℝ)) =
                Real.cos (2 * Real.pi * (ν : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
              have h1 : θ * ((Q * n + j + 1 : ℕ) : ℝ) =
                  2 * Real.pi * (ν : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) +
                    ((Q * ν : ℕ) : ℝ) * (2 * Real.pi) := by
                simp only [θ]; push_cast; field_simp [hn_pos.ne']; ring
              rw [h1, Real.cos_add_nat_mul_two_pi]
            rw [hcos, hcast, hidx]
      have hsumm_b : Summable (fun q : ℕ => ∑ l ∈ Finset.Icc 1 n, r ^ (q * n + l) *
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            ((q : ℝ) * (n : ℝ) + (l : ℝ))) := by
        have hdom : Summable (fun q : ℕ => 4 * (n : ℝ) / ((q : ℝ) + 1) ^ 2) := by
          have h := ((summable_nat_add_iff 1).mpr
            ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).mul_left (4 * (n : ℝ))
          refine h.congr fun q => ?_; push_cast; ring
        exact Summable.of_norm_bounded hdom fun q => by
          simpa [Real.norm_eq_abs] using hblock_bound r hr0.le hr1.le q
      have hlim' : Tendsto (fun Q : ℕ => ∑ q ∈ Finset.range Q, ∑ l ∈ Finset.Icc 1 n,
          r ^ (q * n + l) * Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            ((q : ℝ) * (n : ℝ) + (l : ℝ))) atTop
          (𝓝 (-Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)))) :=
        hlim.congr hblock_eq
      exact hsumm_b.hasSum_iff_tendsto_nat.mpr hlim'
    exact hgroup.tsum_eq
  -- Pass `r → 1-` inside the block sum by dominated convergence
  have hdom : Summable (fun q : ℕ => 4 * (n : ℝ) / ((q : ℝ) + 1) ^ 2) := by
    have h := ((summable_nat_add_iff 1).mpr
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).mul_left (4 * (n : ℝ))
    refine h.congr fun q => ?_; push_cast; ring
  have hlim_sum : Tendsto (fun r : ℝ => ∑' q : ℕ, ∑ l ∈ Finset.Icc 1 n,
      r ^ (q * n + l) * Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
        ((q : ℝ) * (n : ℝ) + (l : ℝ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑' q : ℕ, ∑ l ∈ Finset.Icc 1 n,
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
          ((q : ℝ) * (n : ℝ) + (l : ℝ)))) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun q => ?_) ?_
    · have hcont : Continuous (fun r : ℝ => ∑ l ∈ Finset.Icc 1 n,
          r ^ (q * n + l) * Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            ((q : ℝ) * (n : ℝ) + (l : ℝ))) := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
      filter_upwards [hIoo] with r hr q
      simpa [Real.norm_eq_abs] using hblock_bound r hr.1.le hr.2.le q
  have hsin_pos : 0 < Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos (by exact_mod_cast hνpos)) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr
        (mul_lt_mul_of_pos_left (by exact_mod_cast (show ν < n by omega)) Real.pi_pos))
  have hlim_rhs : Tendsto (fun r : ℝ => -Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 (-Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))))) := by
    have h1 : 1 - 2 * (1 : ℝ) * Real.cos θ + 1 ^ 2 =
        (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) ^ 2 := by
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2 := by
        have : θ = 2 * (Real.pi * (ν : ℝ) / (n : ℝ)) := by simp only [θ]; ring
        rw [this, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi * (ν : ℝ) / (n : ℝ))]
      rw [hcos2]; ring
    have hsqrt : Real.sqrt (1 - 2 * (1 : ℝ) * Real.cos θ + 1 ^ 2) =
        2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) := by
      rw [h1, Real.sqrt_sq (by linarith)]
    have hcont : ContinuousAt
        (fun r : ℝ => -Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2))) 1 := by
      refine ContinuousAt.neg (ContinuousAt.log ?_ ?_)
      · fun_prop
      · rw [hsqrt]; linarith
    rw [← hsqrt]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (∑' q : ℕ, ∑ l ∈ Finset.Icc 1 n,
      Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ))) =
      -Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) := by
    have hlim_sum' : Tendsto (fun r : ℝ => -Real.log (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑' q : ℕ, ∑ l ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            ((q : ℝ) * (n : ℝ) + (l : ℝ)))) := by
      refine hlim_sum.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hval_r r hr.1 hr.2
    exact tendsto_nhds_unique hlim_sum' hlim_rhs
  have hsumm1 : Summable (fun q : ℕ => ∑ l ∈ Finset.Icc 1 n,
      Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ))) := by
    exact Summable.of_norm_bounded hdom fun q => by
      simpa [Real.norm_eq_abs] using hblock_bound 1 zero_le_one le_rfl q
  rw [← heq]
  exact hsumm1.hasSum

/-- Exact integral representation of `watsonCosSum n ν`:
`watsonCosSum n ν + (2 * n / π) * log (2 * sin (π * ν / n)) =
  -(4 * n / π) * ∫ t in Ioi 0, (1 / (exp (2 * n * t) + 1)) *
    (sinh (2 * t) / (cosh (2 * t) - cos (2 * π * ν / n)))`. -/
private lemma watsonCosSum_add_log_eq_integral {n ν : ℕ} (hn : 2 ≤ n) (hνpos : 1 ≤ ν)
    (hνmax : ν ≤ n - 1) :
    watsonCosSum n ν +
        (2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) =
      -(4 * (n : ℝ) / Real.pi) *
        ∫ t in Ioi (0 : ℝ),
          (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) *
            (Real.sinh (2 * t) /
              (Real.cosh (2 * t) - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Step 1: Change variable `u = 2 * t`
  have hchange : 2 * ∫ t in Ioi (0 : ℝ),
      (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) *
        (Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) =
      ∫ u in Ioi (0 : ℝ),
        (1 / (Real.exp ((n : ℝ) * u) + 1)) *
          (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => (1 / (Real.exp ((n : ℝ) * u) + 1)) *
        (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))))
      (0 : ℝ) (show (0 : ℝ) < 2 by norm_num)
    simp only [mul_zero, smul_eq_mul] at h
    have h2 : (∫ t in Ioi (0 : ℝ),
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) *
          (Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ))))) =
        (2 : ℝ)⁻¹ * ∫ u in Ioi (0 : ℝ),
          (1 / (Real.exp ((n : ℝ) * u) + 1)) *
            (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) := by
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf
    rw [h2]; ring
  -- Step 2: Evaluate `J_l` as a `tsum` over `m : ℕ` for each `l ∈ Icc 1 (n - 1)`
  have hJl : ∀ l ∈ Finset.Icc 1 (n - 1),
      IntegrableOn (fun u : ℝ =>
        (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
          ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u)))) (Ioi 0) ∧
      (2 * (n : ℝ) * (∫ u in Ioi (0 : ℝ),
        (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
          ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u)))) =
      ∑' m : ℕ, (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
        1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
        1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ))))) ∧
      Summable (fun m : ℕ =>
        1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
        1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
        1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ)))) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hln : l ≤ n - 1 := (Finset.mem_Icc.mp hl).2
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl1
    have hnl_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - l by omega)
    let f (u : ℝ) : ℝ :=
      (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
        ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u)))
    have hf_rewrite : ∀ u : ℝ, 0 < u →
        f u = (Real.exp (-(n : ℝ) * u) + Real.exp (-(2 * (n : ℝ)) * u) -
          Real.exp (-((n + l : ℕ) : ℝ) * u) - Real.exp (-((2 * n - l : ℕ) : ℝ) * u)) /
          (1 - Real.exp (-(2 * (n : ℝ)) * u)) := by
      intro u hu
      dsimp only [f]
      have hden1 : Real.exp ((n : ℝ) * u) + 1 ≠ 0 := by positivity
      have hden2 : 1 - Real.exp (-(n : ℝ) * u) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
      have hden3 : 1 - Real.exp (-(2 * (n : ℝ)) * u) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
      have he1 : Real.exp (-(n : ℝ) * u) * (Real.exp ((n : ℝ) * u) + 1) *
          (1 - Real.exp (-(n : ℝ) * u)) = 1 - Real.exp (-(2 * (n : ℝ)) * u) := by
        have h1 : Real.exp (-(n : ℝ) * u) * Real.exp ((n : ℝ) * u) = 1 := by
          rw [← Real.exp_add]; simp
        have h2 : Real.exp (-(n : ℝ) * u) * Real.exp (-(n : ℝ) * u) =
            Real.exp (-(2 * (n : ℝ)) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(n : ℝ) * u) * (Real.exp ((n : ℝ) * u) + 1) *
              (1 - Real.exp (-(n : ℝ) * u))
            = (Real.exp (-(n : ℝ) * u) * Real.exp ((n : ℝ) * u) + Real.exp (-(n : ℝ) * u)) *
              (1 - Real.exp (-(n : ℝ) * u)) := by ring
          _ = (1 + Real.exp (-(n : ℝ) * u)) * (1 - Real.exp (-(n : ℝ) * u)) := by rw [h1]
          _ = 1 - Real.exp (-(n : ℝ) * u) * Real.exp (-(n : ℝ) * u) := by ring
          _ = 1 - Real.exp (-(2 * (n : ℝ)) * u) := by rw [h2]
      have hnum : Real.exp (-(n : ℝ) * u) *
          ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u))) =
          Real.exp (-(n : ℝ) * u) + Real.exp (-(2 * (n : ℝ)) * u) -
            Real.exp (-((n + l : ℕ) : ℝ) * u) - Real.exp (-((2 * n - l : ℕ) : ℝ) * u) := by
        have ha : Real.exp (-(n : ℝ) * u) * Real.exp (-(l : ℝ) * u) =
            Real.exp (-((n + l : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hb : Real.exp (-(n : ℝ) * u) * Real.exp (-((n - l : ℕ) : ℝ) * u) =
            Real.exp (-((2 * n - l : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1
          rw [Nat.cast_sub (show l ≤ n by omega), Nat.cast_sub (show l ≤ 2 * n by omega)]
          push_cast; ring
        have hc : Real.exp (-(l : ℝ) * u) * Real.exp (-((n - l : ℕ) : ℝ) * u) =
            Real.exp (-(n : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub (show l ≤ n by omega)]; ring
        have hd : Real.exp (-(n : ℝ) * u) * Real.exp (-(n : ℝ) * u) =
            Real.exp (-(2 * (n : ℝ)) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(n : ℝ) * u) *
              ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)))
            = Real.exp (-(n : ℝ) * u) - Real.exp (-(n : ℝ) * u) * Real.exp (-(l : ℝ) * u) -
              Real.exp (-(n : ℝ) * u) * Real.exp (-((n - l : ℕ) : ℝ) * u) +
              Real.exp (-(n : ℝ) * u) *
                (Real.exp (-(l : ℝ) * u) * Real.exp (-((n - l : ℕ) : ℝ) * u)) := by ring
          _ = Real.exp (-(n : ℝ) * u) + Real.exp (-(2 * (n : ℝ)) * u) -
              Real.exp (-((n + l : ℕ) : ℝ) * u) - Real.exp (-((2 * n - l : ℕ) : ℝ) * u) := by
              rw [ha, hb, hc, hd]; ring
      rw [div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
      have hexp_ne : Real.exp (-(n : ℝ) * u) ≠ 0 := Real.exp_ne_zero _
      apply mul_left_cancel₀ hexp_ne
      calc Real.exp (-(n : ℝ) * u) *
            ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) *
              (1 - Real.exp (-(2 * (n : ℝ)) * u)))
          = (Real.exp (-(n : ℝ) * u) *
              ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)))) *
              (1 - Real.exp (-(2 * (n : ℝ)) * u)) := by ring
        _ = (Real.exp (-(n : ℝ) * u) + Real.exp (-(2 * (n : ℝ)) * u) -
              Real.exp (-((n + l : ℕ) : ℝ) * u) - Real.exp (-((2 * n - l : ℕ) : ℝ) * u)) *
              (Real.exp (-(n : ℝ) * u) * (Real.exp ((n : ℝ) * u) + 1) *
                (1 - Real.exp (-(n : ℝ) * u))) := by rw [hnum, he1]
        _ = Real.exp (-(n : ℝ) * u) *
              ((Real.exp (-(n : ℝ) * u) + Real.exp (-(2 * (n : ℝ)) * u) -
                Real.exp (-((n + l : ℕ) : ℝ) * u) - Real.exp (-((2 * n - l : ℕ) : ℝ) * u)) *
                ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u)))) := by ring
    have hf_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ f u := by
      intro u hu
      dsimp only [f]
      have h1 : 0 ≤ 1 - Real.exp (-(l : ℝ) * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h2 : 0 ≤ 1 - Real.exp (-((n - l : ℕ) : ℝ) * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h3 : 0 < 1 - Real.exp (-(n : ℝ) * u) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      exact div_nonneg (mul_nonneg h1 h2) (mul_pos (by positivity) h3).le
    have hf_le : ∀ u : ℝ, 0 < u → f u ≤ Real.exp (-(n : ℝ) * u) := by
      intro u hu
      dsimp only [f]
      have h1 : 1 - Real.exp (-(l : ℝ) * u) ≤ 1 - Real.exp (-(n : ℝ) * u) := by
        have : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
        linarith [Real.exp_le_exp.mpr (show -(n : ℝ) * u ≤ -(l : ℝ) * u by nlinarith)]
      have h2 : 1 - Real.exp (-((n - l : ℕ) : ℝ) * u) ≤ 1 := by
        linarith [Real.exp_pos (-((n - l : ℕ) : ℝ) * u)]
      have h3 : 0 < 1 - Real.exp (-(n : ℝ) * u) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have h4 : 0 ≤ 1 - Real.exp (-(l : ℝ) * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h5 : 0 ≤ 1 - Real.exp (-((n - l : ℕ) : ℝ) * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hnum : (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) ≤
          1 - Real.exp (-(n : ℝ) * u) := by nlinarith
      calc (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
            ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u)))
          ≤ (1 - Real.exp (-(n : ℝ) * u)) /
              ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u))) :=
            div_le_div_of_nonneg_right hnum (mul_pos (by positivity) h3).le
        _ = 1 / (Real.exp ((n : ℝ) * u) + 1) := by
            rw [mul_comm (Real.exp ((n : ℝ) * u) + 1), ← div_div, div_self h3.ne']
        _ ≤ 1 / Real.exp ((n : ℝ) * u) :=
            one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
        _ = Real.exp (-(n : ℝ) * u) := by rw [one_div, ← Real.exp_neg, neg_mul]
    have hf_int : IntegrableOn f (Ioi 0) := by
      have hdom := integrableOn_exp_mul_Ioi (a := -(n : ℝ)) (by linarith) 0
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
        have h3 : 0 < 1 - Real.exp (-(n : ℝ) * u) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hu]))
        exact (mul_pos (by positivity) h3).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_of_nonneg (hf_nonneg u hu)]
        exact hf_le u hu
    refine ⟨hf_int, ?_⟩
    -- Expand `1 / (1 - e^(-2nu)) = ∑' m, e^(-2mnu)` and integrate term-by-term
    let gterm (m : ℕ) (u : ℝ) : ℝ :=
      Real.exp (-((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) * u) +
      Real.exp (-((2 * m + 2 : ℕ) : ℝ) * (n : ℝ) * u) -
      Real.exp (-(((2 * m + 1) * n + l : ℕ) : ℝ) * u) -
      Real.exp (-(((2 * m + 2) * n - l : ℕ) : ℝ) * u)
    have hgterm_int : ∀ m : ℕ, IntegrableOn (gterm m) (Ioi 0) := by
      intro m
      have h1 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 1 : ℕ) : ℝ) * (n : ℝ)))
        (neg_lt_zero.mpr (by positivity)) 0
      have h2 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 2 : ℕ) : ℝ) * (n : ℝ)))
        (neg_lt_zero.mpr (by positivity)) 0
      have h3 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 1) * n + l : ℕ) : ℝ))
        (neg_lt_zero.mpr (by positivity)) 0
      have hlt4 : l < (2 * m + 2) * n := by
        have h1 : n ≤ (2 * m + 2) * n := Nat.le_mul_of_pos_left n (by omega)
        omega
      have h4 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 2) * n - l : ℕ) : ℝ))
        (neg_lt_zero.mpr (by exact_mod_cast Nat.sub_pos_of_lt hlt4)) 0
      have : gterm m = fun u =>
          Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (n : ℝ)) * u) +
          Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * (n : ℝ)) * u) -
          Real.exp (-(((2 * m + 1) * n + l : ℕ) : ℝ) * u) -
          Real.exp (-(((2 * m + 2) * n - l : ℕ) : ℝ) * u) := by
        ext u; simp only [gterm, neg_mul]
      rw [this]
      exact ((h1.add h2).sub h3).sub h4
    have hgterm_val : ∀ m : ℕ, 2 * (n : ℝ) * (∫ u in Ioi (0 : ℝ), gterm m u) =
        1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
        1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
        1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ))) := by
      intro m
      have hi : ∀ c : ℝ, 0 < c → (∫ u in Ioi (0 : ℝ), Real.exp (-c * u)) = 1 / c := fun c hc => by
        simpa using integral_pow_mul_exp_neg_Ioi hc 0
      have h1 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 1 : ℕ) : ℝ) * (n : ℝ)))
        (neg_lt_zero.mpr (by positivity)) 0
      have h2 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 2 : ℕ) : ℝ) * (n : ℝ)))
        (neg_lt_zero.mpr (by positivity)) 0
      have h3 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 1) * n + l : ℕ) : ℝ))
        (neg_lt_zero.mpr (by positivity)) 0
      have hlt4 : l < (2 * m + 2) * n := by
        have h1 : n ≤ (2 * m + 2) * n := Nat.le_mul_of_pos_left n (by omega)
        omega
      have h4_pos : 0 < (((2 * m + 2) * n - l : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hlt4
      have h4 := integrableOn_exp_mul_Ioi (a := -(((2 * m + 2) * n - l : ℕ) : ℝ)) (by linarith) 0
      have h12 : IntegrableOn (fun u =>
          Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (n : ℝ)) * u) +
          Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * (n : ℝ)) * u)) (Ioi 0) := h1.add h2
      have h123 : IntegrableOn (fun u =>
          Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (n : ℝ)) * u) +
          Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * (n : ℝ)) * u) -
          Real.exp (-(((2 * m + 1) * n + l : ℕ) : ℝ) * u)) (Ioi 0) := h12.sub h3
      have hrew : gterm m = fun u =>
          Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (n : ℝ)) * u) +
          Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * (n : ℝ)) * u) -
          Real.exp (-(((2 * m + 1) * n + l : ℕ) : ℝ) * u) -
          Real.exp (-(((2 * m + 2) * n - l : ℕ) : ℝ) * u) := by
        ext u; simp only [gterm, neg_mul]
      rw [hrew]
      dsimp only
      rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2,
        hi _ (by positivity), hi _ (by positivity), hi _ (by positivity), hi _ h4_pos]
      have hsub : (((2 * m + 2) * n - l : ℕ) : ℝ) = (2 * (m : ℝ) + 2) * (n : ℝ) - (l : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt4)]; push_cast; ring
      rw [hsub]
      push_cast
      have hd1 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hd2 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hd3 : (m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ)) ≠ 0 := by positivity
      have hd4 : (m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ)) ≠ 0 := by
        have : (l : ℝ) / (2 * (n : ℝ)) < 1 :=
          (div_lt_one (by positivity)).mpr (by
            have : (l : ℝ) < n := by exact_mod_cast (show l < n by omega)
            linarith)
        linarith
      field_simp [hn_pos.ne', hd1, hd2, hd3, hd4]
    have hpartial : ∀ (K : ℕ) (u : ℝ), 0 < u →
        ∑ m ∈ Finset.range K, gterm m u =
          f u * (1 - Real.exp (-(2 * (n : ℝ)) * u) ^ K) := by
      intro K u hu
      have hterm : ∀ m : ℕ, gterm m u =
          (Real.exp (-(n : ℝ) * u) + Real.exp (-(2 * (n : ℝ)) * u) -
            Real.exp (-((n + l : ℕ) : ℝ) * u) - Real.exp (-((2 * n - l : ℕ) : ℝ) * u)) *
          Real.exp (-(2 * (n : ℝ)) * u) ^ m := by
        intro m
        dsimp only [gterm]
        rw [← Real.exp_nat_mul]
        have h1 : Real.exp (-(n : ℝ) * u) * Real.exp ((m : ℝ) * (-(2 * (n : ℝ)) * u)) =
            Real.exp (-((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h2 : Real.exp (-(2 * (n : ℝ)) * u) * Real.exp ((m : ℝ) * (-(2 * (n : ℝ)) * u)) =
            Real.exp (-((2 * m + 2 : ℕ) : ℝ) * (n : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h3 : Real.exp (-((n + l : ℕ) : ℝ) * u) * Real.exp ((m : ℝ) * (-(2 * (n : ℝ)) * u)) =
            Real.exp (-(((2 * m + 1) * n + l : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h4 :
            Real.exp (-((2 * n - l : ℕ) : ℝ) * u) * Real.exp ((m : ℝ) * (-(2 * (n : ℝ)) * u)) =
            Real.exp (-(((2 * m + 2) * n - l : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1
          have hle4 : l ≤ (2 * m + 2) * n := by
            have h1 : n ≤ (2 * m + 2) * n := Nat.le_mul_of_pos_left n (by omega)
            omega
          rw [Nat.cast_sub (show l ≤ 2 * n by omega), Nat.cast_sub hle4]
          push_cast; ring
        rw [← h1, ← h2, ← h3, ← h4]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hden : 1 - Real.exp (-(2 * (n : ℝ)) * u) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
      have hsum_eq : ∑ m ∈ Finset.range K, Real.exp (-(2 * (n : ℝ)) * u) ^ m =
          (1 - Real.exp (-(2 * (n : ℝ)) * u) ^ K) / (1 - Real.exp (-(2 * (n : ℝ)) * u)) :=
        eq_div_of_mul_eq hden (geom_sum_mul_neg (Real.exp (-(2 * (n : ℝ)) * u)) K)
      rw [hsum_eq, hf_rewrite u hu]
      ring
    have hlim_int : Tendsto (fun K : ℕ => ∫ u in Ioi (0 : ℝ), ∑ m ∈ Finset.range K, gterm m u)
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), f u)) := by
      refine tendsto_integral_of_dominated_convergence f
        (fun K => (integrableOn_finset_sum _ fun m _ => hgterm_int m).aestronglyMeasurable)
        hf_int ?_ ?_
      · intro K
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [hpartial K u hu, Real.norm_of_nonneg (mul_nonneg (hf_nonneg u hu) (by
          have : Real.exp (-(2 * (n : ℝ)) * u) ^ K ≤ 1 :=
            pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith))
          linarith))]
        exact mul_le_of_le_one_right (hf_nonneg u hu)
          (by linarith [pow_nonneg (Real.exp_pos (-(2 * (n : ℝ)) * u)).le K])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        have hq : ‖Real.exp (-(2 * (n : ℝ)) * u)‖ < 1 := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith
        have hlim :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).const_mul (f u)
        simpa using hlim.congr (fun K => (hpartial K u hu).symm)
    have hlim_2n : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K,
        (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
          1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
          1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ)))))
        atTop (𝓝 (2 * (n : ℝ) * ∫ u in Ioi (0 : ℝ), f u)) := by
      have h := hlim_int.const_mul (2 * (n : ℝ))
      refine h.congr fun K => ?_
      rw [setIntegral_finset_sum _ fun m _ => hgterm_int m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => hgterm_val m
    have hsumm_Jl : Summable (fun m : ℕ =>
        1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
        1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
        1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ)))) := by
      have hdom : Summable (fun m : ℕ => 2 / ((m : ℝ) + 1 / 2) ^ 2) := by
        have h := ((summable_nat_add_iff 1).mpr
          ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).mul_left 8
        refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h
        have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        have h1 : (((m + 1 : ℕ) : ℝ)) / 2 ≤ (m : ℝ) + 1 / 2 := by push_cast; linarith
        have h2 : (((m + 1 : ℕ) : ℝ)) ^ 2 / 4 ≤ ((m : ℝ) + 1 / 2) ^ 2 := by nlinarith
        calc 2 / ((m : ℝ) + 1 / 2) ^ 2
            ≤ 2 / ((((m + 1 : ℕ) : ℝ)) ^ 2 / 4) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
          _ = 8 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
      refine Summable.of_norm_bounded hdom fun m => ?_
      set x : ℝ := (l : ℝ) / (2 * (n : ℝ))
      have hx0 : 0 < x := by positivity
      have hx1 : x < 1 / 2 := by
        have : (l : ℝ) < n := by exact_mod_cast (show l < n by omega)
        dsimp only [x]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hd1 : 0 < (m : ℝ) + 1 / 2 := by positivity
      have hd2 : 0 < (m : ℝ) + 1 := by positivity
      have hd3 : 0 < (m : ℝ) + 1 / 2 + x := by positivity
      have hd4 : 0 < (m : ℝ) + 1 - x := by linarith
      have h1 : 1 / ((m : ℝ) + 1 / 2) - 1 / ((m : ℝ) + 1 / 2 + x) =
          x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) := by
        field_simp [hd1.ne', hd3.ne']; ring
      have h2 : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 - x) =
          -(x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x))) := by
        field_simp [hd2.ne', hd4.ne']; ring
      have heq : 1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
          1 / ((m : ℝ) + 1 / 2 + x) - 1 / ((m : ℝ) + 1 - x) =
          x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) -
          x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x)) := by linarith [h1, h2]
      rw [heq, Real.norm_eq_abs]
      have ha : 0 ≤ x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) := by positivity
      have hb : 0 ≤ x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x)) := by positivity
      have ha_le : x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) ≤
          1 / ((m : ℝ) + 1 / 2) ^ 2 := by
        have hden : ((m : ℝ) + 1 / 2) ^ 2 ≤ ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x) := by
          nlinarith
        calc x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x))
            ≤ 1 / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 1 / ((m : ℝ) + 1 / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hden
      have hb_le : x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x)) ≤ 1 / ((m : ℝ) + 1 / 2) ^ 2 := by
        have hden : ((m : ℝ) + 1 / 2) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 - x) := by nlinarith
        calc x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x))
            ≤ 1 / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 1 / ((m : ℝ) + 1 / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hden
      calc |x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) -
              x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x))|
          ≤ |x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x))| +
              |x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x))| := abs_sub _ _
        _ = x / (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + x)) +
              x / (((m : ℝ) + 1) * ((m : ℝ) + 1 - x)) := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ 2 / ((m : ℝ) + 1 / 2) ^ 2 := by
            have hsum2 : 1 / ((m : ℝ) + 1 / 2) ^ 2 + 1 / ((m : ℝ) + 1 / 2) ^ 2 =
                2 / ((m : ℝ) + 1 / 2) ^ 2 := by ring
            linarith
    exact ⟨(hsumm_Jl.hasSum_iff_tendsto_nat.mpr hlim_2n).tsum_eq.symm, hsumm_Jl⟩
  -- Step 3: Combine `2 * n * I = -∑ l, cos(2πνl/n) * (2 * n * J_l)` with `hasSum_block_cos_div`
  -- and `tsum_alternating_csc`
  have h2nI : 2 * (n : ℝ) * (∫ u in Ioi (0 : ℝ),
      (1 / (Real.exp ((n : ℝ) * u) + 1)) *
        (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ))))) =
      -2 * (n : ℝ) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
        Real.pi * watsonCosSum n ν := by
    have hint_eq : (∫ u in Ioi (0 : ℝ),
        (1 / (Real.exp ((n : ℝ) * u) + 1)) *
          (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ))))) =
        -(∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            ∫ u in Ioi (0 : ℝ),
              (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
                ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u)))) := by
      have h1 : (∫ u in Ioi (0 : ℝ),
          (1 / (Real.exp ((n : ℝ) * u) + 1)) *
            (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ))))) =
          ∫ u in Ioi (0 : ℝ), -(∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              ((1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
                ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u))))) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu =>
          watson_integrand_finite_decomp hn hνpos hνmax hu
      rw [h1, integral_neg, setIntegral_finset_sum _ fun l hl => (hJl l hl).1.const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    rw [hint_eq, mul_neg, Finset.mul_sum]
    -- Rewrite each term as a `tsum` over `m`, then swap finite sum with `tsum`
    have hsum1 := hasSum_block_cos_div hn hνpos hνmax
    have hsum1_pair : HasSum (fun m : ℕ =>
        (∑ l ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            (((2 * m : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) +
        (∑ l ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))))
        (-Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) := by
      have he := hsum1.summable.comp_injective
        (fun a b (h : 2 * a = 2 * b) => by omega)
      have ho := hsum1.summable.comp_injective
        (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
      have htot := tsum_even_add_odd
        (f := fun q : ℕ => ∑ l ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) / ((q : ℝ) * (n : ℝ) + (l : ℝ)))
        he ho
      rw [hsum1.tsum_eq] at htot
      rw [← htot]
      exact he.hasSum.add ho.hasSum
    have hsum2 : HasSum (fun m : ℕ =>
        ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + (l : ℝ) / (n : ℝ)) +
             1 / (2 * (m : ℝ) + 1 - (l : ℝ) / (n : ℝ)) -
             1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ)) -
             1 / (2 * (m : ℝ) + 2 - (l : ℝ) / (n : ℝ))))
        (Real.pi * watsonCosSum n ν) := by
      unfold watsonCosSum
      rw [Finset.mul_sum]
      refine hasSum_sum fun l hl => ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hln : l ≤ n - 1 := (Finset.mem_Icc.mp hl).2
      have hx0 : 0 < (l : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hl1) hn_pos
      have hx1 : (l : ℝ) / (n : ℝ) < 1 :=
        (div_lt_one hn_pos).mpr (by exact_mod_cast (show l < n by omega))
      have h := (tsum_alternating_csc hx0 hx1).mul_left
        (Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)))
      convert h using 1
      · rw [mul_div_assoc]
        ring_nf
    have hcomb := (hsum1_pair.mul_left (2 * (n : ℝ))).sub hsum2
    -- Show the `m`-th term of `hcomb` equals the `m`-th term of `-∑ l, cos * (2n * J_l)`
    have hterm_id : ∀ m : ℕ,
        2 * (n : ℝ) * ((∑ l ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            (((2 * m : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) +
        (∑ l ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (l : ℝ)))) -
        (∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + (l : ℝ) / (n : ℝ)) +
             1 / (2 * (m : ℝ) + 1 - (l : ℝ) / (n : ℝ)) -
             1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ)) -
             1 / (2 * (m : ℝ) + 2 - (l : ℝ) / (n : ℝ)))) =
        -(∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
              1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
              1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ))))) := by
      intro m
      have hsplit_n : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hcos_n : Real.cos (2 * Real.pi * (ν : ℝ) * (n : ℝ) / (n : ℝ)) = 1 := by
        have : 2 * Real.pi * (ν : ℝ) * (n : ℝ) / (n : ℝ) = (ν : ℕ) * (2 * Real.pi) := by
          field_simp [hn_pos.ne']
        rw [this, Real.cos_nat_mul_two_pi]
      rw [hsplit_n, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hcos_n]
      have hcos_sym : ∀ f : ℕ → ℝ,
          ∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * f (n - l) =
          ∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * f l := by
        intro f
        refine Finset.sum_bij (fun l _ => n - l) (fun l hl => ?_) (fun a ha b hb h => ?_)
          (fun l hl => ?_) (fun l hl => ?_)
        · simp only [Finset.mem_Icc] at hl ⊢; omega
        · simp only [Finset.mem_Icc] at ha hb; omega
        · simp only [Finset.mem_Icc] at hl
          exact ⟨n - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Icc] at hl
          have hsub : n - (n - l) = l := by omega
          have hcos : Real.cos (2 * Real.pi * (ν : ℝ) * ((n - l : ℕ) : ℝ) / (n : ℝ)) =
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) := by
            have hle : l ≤ n := by omega
            have h1 : 2 * Real.pi * (ν : ℝ) * ((n - l : ℕ) : ℝ) / (n : ℝ) =
                -(2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) + (ν : ℕ) * (2 * Real.pi) := by
              rw [Nat.cast_sub hle]; field_simp [hn_pos.ne']; ring
            rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
          rw [hcos]
      -- Simplify the `l = n` constants using `∑ cos = -1`
      have hconst_n : 2 * (n : ℝ) *
          (1 / (((2 * m : ℕ) : ℝ) * (n : ℝ) + (n : ℝ)) +
           1 / (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (n : ℝ))) =
          -(∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1))) := by
        rw [← Finset.sum_mul, sum_cos_roots_of_unity hn hνpos hνmax]
        push_cast
        have h1 : (2 * (m : ℝ)) * (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) * ((m : ℝ) + 1 / 2) := by ring
        have h2 : (2 * (m : ℝ) + 1) * (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) * ((m : ℝ) + 1) := by ring
        rw [h1, h2]
        have hd1 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
        have hd2 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn_pos.ne', hd1, hd2]
      -- For the `Icc 1 (n - 1)` sum, pair `l` and `n - l`
      have hsym1 : ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + 1 - (l : ℝ) / (n : ℝ))) =
          ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + (l : ℝ) / (n : ℝ))) := by
        have h := hcos_sym (fun k => 1 / (2 * (m : ℝ) + (k : ℝ) / (n : ℝ)))
        rw [← h]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ n := by simp only [Finset.mem_Icc] at hl; omega
        congr 2
        rw [Nat.cast_sub hle, sub_div, div_self hn_pos.ne']
        ring
      have hsym2 : ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + 2 - (l : ℝ) / (n : ℝ))) =
          ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ))) := by
        have h := hcos_sym (fun k => 1 / (2 * (m : ℝ) + 1 + (k : ℝ) / (n : ℝ)))
        rw [← h]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ n := by simp only [Finset.mem_Icc] at hl; omega
        congr 2
        rw [Nat.cast_sub hle, sub_div, div_self hn_pos.ne']
        ring
      have hsym3 : ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ)))) =
          ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ)))) := by
        have h := hcos_sym (fun k => 1 / ((m : ℝ) + 1 / 2 + (k : ℝ) / (2 * (n : ℝ))))
        rw [← h]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ n := by simp only [Finset.mem_Icc] at hl; omega
        congr 2
        rw [Nat.cast_sub hle]
        field_simp [hn_pos.ne']
        ring
      have hsum2_simp : (∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / (2 * (m : ℝ) + (l : ℝ) / (n : ℝ)) +
             1 / (2 * (m : ℝ) + 1 - (l : ℝ) / (n : ℝ)) -
             1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ)) -
             1 / (2 * (m : ℝ) + 2 - (l : ℝ) / (n : ℝ)))) =
          2 * (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / (2 * (m : ℝ) + (l : ℝ) / (n : ℝ)))) -
          2 * (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ)))) := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym1, hsym2]
        ring
      have hrhs_simp : -(∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
              1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
              1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ))))) =
          -(∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1))) +
          2 * (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsym3]
        ring
      rw [hsum2_simp, hrhs_simp, ← hconst_n]
      have heq1 : 2 * (n : ℝ) * (∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            (((2 * m : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) =
          2 * (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / (2 * (m : ℝ) + (l : ℝ) / (n : ℝ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
        push_cast
        have hd : 2 * (m : ℝ) + (l : ℝ) / (n : ℝ) ≠ 0 := by positivity
        have hd' : 2 * (m : ℝ) * (n : ℝ) + (l : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hd, hd']
      have heq2 : 2 * (n : ℝ) * (∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
            (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) =
          2 * (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
        push_cast
        have hd : 2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ) ≠ 0 := by positivity
        have hd' : (2 * (m : ℝ) + 1) * (n : ℝ) + (l : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hd, hd']
      have heq3 : 2 * (∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))))) =
          4 * (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / (2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
        have hd1 : (m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ)) ≠ 0 := by positivity
        have hd2 : 2 * (m : ℝ) + 1 + (l : ℝ) / (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hd1, hd2]
        ring
      have hmul_dist :
          2 * (n : ℝ) *
            ((1 / (((2 * m : ℕ) : ℝ) * (n : ℝ) + (n : ℝ)) +
              ∑ l ∈ Finset.Icc 1 (n - 1),
                Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
                  (((2 * m : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) +
            (1 / (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (n : ℝ)) +
              ∑ l ∈ Finset.Icc 1 (n - 1),
                Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
                  (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (l : ℝ)))) =
          2 * (n : ℝ) *
            (1 / (((2 * m : ℕ) : ℝ) * (n : ℝ) + (n : ℝ)) +
             1 / (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (n : ℝ))) +
          2 * (n : ℝ) *
            (∑ l ∈ Finset.Icc 1 (n - 1),
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
                (((2 * m : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) +
          2 * (n : ℝ) *
            (∑ l ∈ Finset.Icc 1 (n - 1),
              Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) /
                (((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) + (l : ℝ))) := by ring
      rw [hmul_dist, heq1, heq2, heq3]
      ring
    have hcomb' := hcomb.congr_fun fun m => (hterm_id m).symm
    have htsum_eq := hcomb'.tsum_eq
    have hlhs_eq : -(∑ l ∈ Finset.Icc 1 (n - 1),
        2 * (n : ℝ) * (Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          ∫ u in Ioi (0 : ℝ),
            (1 - Real.exp (-(l : ℝ) * u)) * (1 - Real.exp (-((n - l : ℕ) : ℝ) * u)) /
              ((Real.exp ((n : ℝ) * u) + 1) * (1 - Real.exp (-(n : ℝ) * u))))) =
        ∑' m : ℕ, -(∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
              1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
              1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ))))) := by
      rw [tsum_neg]
      congr 1
      have hsumm_each : ∀ l ∈ Finset.Icc 1 (n - 1),
          Summable (fun m : ℕ =>
            Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (1 / ((m : ℝ) + 1 / 2) + 1 / ((m : ℝ) + 1) -
                1 / ((m : ℝ) + 1 / 2 + (l : ℝ) / (2 * (n : ℝ))) -
                1 / ((m : ℝ) + 1 - (l : ℝ) / (2 * (n : ℝ))))) :=
        fun l hl => (hJl l hl).2.2.mul_left _
      rw [Summable.tsum_finsetSum hsumm_each]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [tsum_mul_left, ← (hJl l hl).2.1]
      ring
    rw [hlhs_eq, htsum_eq]
    ring
  -- Divide `h2nI` by `-π` and substitute `hchange`
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  set Iu : ℝ := ∫ u in Ioi (0 : ℝ),
    (1 / (Real.exp ((n : ℝ) * u) + 1)) *
      (Real.sinh u / (Real.cosh u - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ))))
  have hfinal : -(2 * (n : ℝ) / Real.pi) * Iu =
      watsonCosSum n ν +
        (2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) := by
    field_simp [hpi_ne]
    linarith [h2nI]
  rw [← hfinal, ← hchange]
  ring

end Helpers

/--
**Almost-asymptotic expansion of Watson's cosine sum.** Let $n \ge 2$, $N \ge 2$ and $\nu$ be
natural numbers with $1 \le \nu \le n - 1$, and let
$$
C_n(\nu) = \sum_{l=1}^{n-1} \frac{\cos(2 \pi \nu l / n)}{\sin(\pi l / n)}.
$$
For $r \ge 1$ write
$$
T_r(n, \nu) = \frac{(1 - 2^{1-2r}) \, \pi^{2r-1} B_{2r} \, \cot^{(2r-1)}(\pi \nu / n)}
{(2r)! \, n^{2r-1}},
$$
where $B_{2r}$ is the $2r$-th Bernoulli number and $\cot^{(2r-1)}$ is the $(2r-1)$-st derivative
of the cotangent. Then there is a real number $\lambda$ with $0 < \lambda < 1$ such that
$$
C_n(\nu) = -\frac{2n}{\pi} \log\left(2 \sin\frac{\pi \nu}{n}\right) +
2 \sum_{r=1}^{N-1} T_r(n, \nu) + 2 \lambda \, T_N(n, \nu).
$$

Source: Iaroslav V. Blagouchine, *On a Generalization of Watson’s Trigonometric Sum (On Dowker’s Sum
of Order One Half)*, INTEGERS 25 (2025), Article A30, Theorem 3 (printed as Theorem 4).
-/
public theorem watson_cos_sum_almost_asymptotic
    (n ν N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N) (hνpos : 1 ≤ ν)
    (hνmax : ν ≤ n - 1) :
    ∃ remainder : ℝ, 0 < remainder ∧ remainder < 1 ∧
      watsonCosSum n ν =
        -(2 * (n : ℝ) / Real.pi) *
            Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          2 * (∑ r ∈ Finset.Icc 1 (N - 1), watsonExpansionTerm r n ν) +
          2 * remainder * watsonExpansionTerm N n ν := by
  set a : ℝ := Real.pi * (ν : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha0 : 0 < a := div_pos (mul_pos Real.pi_pos (by exact_mod_cast hνpos)) hn_pos
  have ha1 : a < Real.pi :=
    (div_lt_iff₀ hn_pos).mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast (show ν < n by omega)) Real.pi_pos)
  -- For `t > 0`, expand `sinh (2t) / (cosh (2t) - cos (2a))` as truncated geometric series + rem
  let remFn (t : ℝ) : ℝ :=
    ∑' k : ℤ, 1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) *
      (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2))
  let cSum (r : ℕ) : ℝ := ∑' k : ℤ, 1 / (a + (k : ℝ) * Real.pi) ^ (2 * r)
  have hpoint : ∀ t : ℝ, 0 < t →
      Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * a)) =
      (∑ r ∈ Finset.Icc 1 (N - 1), (-1 : ℝ) ^ (r - 1) * t ^ (2 * r - 1) * cSum r) +
        (-1 : ℝ) ^ (N - 1) * t ^ (2 * N - 1) * remFn t := by
    intro t ht
    rw [sinh_div_cosh_sub_cos_eq_tsum ha0 ha1 ht]
    have hterm : ∀ k : ℤ,
        t / ((a + (k : ℝ) * Real.pi) ^ 2 + t ^ 2) =
        (∑ r ∈ Finset.Icc 1 (N - 1),
          (-1 : ℝ) ^ (r - 1) * t ^ (2 * r - 1) * (1 / (a + (k : ℝ) * Real.pi) ^ (2 * r))) +
        (-1 : ℝ) ^ (N - 1) * t ^ (2 * N - 1) *
          (1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) *
            (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2))) := by
      intro k
      set c : ℝ := a + (k : ℝ) * Real.pi
      have hc : c ≠ 0 := add_int_mul_pi_ne_zero ha0 ha1 k
      set q : ℝ := -(t / c) ^ 2
      have h1q : 1 - q = 1 + (t / c) ^ 2 := by simp only [q]; ring
      have h1q_ne : 1 - q ≠ 0 := by rw [h1q]; positivity
      have hgs := geom_sum_mul_neg q (N - 1)
      have hsum_eq : (∑ r ∈ Finset.Icc 1 (N - 1),
          (-1 : ℝ) ^ (r - 1) * t ^ (2 * r - 1) * (1 / c ^ (2 * r))) =
          (t / c ^ 2) * ∑ j ∈ Finset.range (N - 1), q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r - 1) (fun r hr => ?_) (fun r1 hr1 r2 hr2 h => ?_)
          (fun j hj => ?_) (fun r hr => ?_)
        · simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · simp only [Finset.mem_Icc] at hr1 hr2; omega
        · simp only [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Icc] at hr
          dsimp only [q]
          rw [neg_pow ((t / c) ^ 2), div_pow, div_pow, ← pow_mul, ← pow_mul]
          have h1 : 2 * r - 1 = 1 + 2 * (r - 1) := by omega
          have h2 : 2 * r = 2 + 2 * (r - 1) := by omega
          rw [h1, h2, pow_add, pow_add, pow_one]
          field_simp [hc]
      have hrem_eq : (-1 : ℝ) ^ (N - 1) * t ^ (2 * N - 1) *
          (1 / (c ^ (2 * N) * (1 + (t / c) ^ 2))) =
          (t / c ^ 2) * (q ^ (N - 1) / (1 - q)) := by
        rw [h1q]
        dsimp only [q]
        rw [neg_pow ((t / c) ^ 2), div_pow, div_pow, ← pow_mul, ← pow_mul]
        have h1 : 2 * N - 1 = 1 + 2 * (N - 1) := by omega
        have h2 : 2 * N = 2 + 2 * (N - 1) := by omega
        rw [h1, h2, pow_add, pow_add, pow_one]
        have hden : 1 + t ^ 2 / c ^ 2 ≠ 0 := by positivity
        field_simp [hc, hden]
      rw [hsum_eq, hrem_eq, ← mul_add]
      have hgeom_id : (∑ j ∈ Finset.range (N - 1), q ^ j) + q ^ (N - 1) / (1 - q) =
          1 / (1 - q) := by
        field_simp [h1q_ne]
        linarith [hgs]
      rw [hgeom_id, h1q]
      have hden : c ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [hc, hden]
    simp_rw [hterm]
    have hsumm_r : ∀ r ∈ Finset.Icc 1 (N - 1),
        Summable (fun k : ℤ => (-1 : ℝ) ^ (r - 1) * t ^ (2 * r - 1) *
          (1 / (a + (k : ℝ) * Real.pi) ^ (2 * r))) := fun r hr =>
      (summable_inv_add_int_mul_pi_pow ha0 ha1 (Finset.mem_Icc.mp hr).1).mul_left _
    have hsumm_rem : Summable (fun k : ℤ =>
        (-1 : ℝ) ^ (N - 1) * t ^ (2 * N - 1) *
          (1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) *
            (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2)))) := by
      refine Summable.mul_left _ ?_
      refine Summable.of_nonneg_of_le (fun k => by
        have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
        positivity) (fun k => ?_) (summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega))
      have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
        have := add_int_mul_pi_ne_zero ha0 ha1 k
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero this) N
      exact one_div_le_one_div_of_le hpos
        (le_mul_of_one_le_right hpos.le
          (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
    rw [Summable.tsum_add (summable_sum hsumm_r) hsumm_rem,
      Summable.tsum_finsetSum hsumm_r, tsum_mul_left]
    congr 1
    refine Finset.sum_congr rfl fun r _ => tsum_mul_left
  -- For every `t > 0`, `0 < remFn t < cSum N`
  have hrem_pos : ∀ t : ℝ, 0 < t → 0 < remFn t := by
    intro t ht
    have hsumm : Summable (fun k : ℤ =>
        1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) * (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2))) := by
      refine Summable.of_nonneg_of_le (fun k => by
        have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
        positivity) (fun k => ?_) (summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega))
      have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
      exact one_div_le_one_div_of_le hpos
        (le_mul_of_one_le_right hpos.le
          (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
    have h0 : 0 < 1 / ((a + ((0 : ℤ) : ℝ) * Real.pi) ^ (2 * N) *
        (1 + (t / (a + ((0 : ℤ) : ℝ) * Real.pi)) ^ 2)) := by
      simp only [Int.cast_zero, zero_mul, add_zero]
      positivity
    exact lt_of_lt_of_le h0 (hsumm.le_tsum (0 : ℤ) fun k _ => by
      have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
      positivity)
  have hrem_lt : ∀ t : ℝ, 0 < t → remFn t < cSum N := by
    intro t ht
    have hsumm_rem : Summable (fun k : ℤ =>
        1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) * (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2))) := by
      refine Summable.of_nonneg_of_le (fun k => by
        have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
        positivity) (fun k => ?_) (summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega))
      have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
      exact one_div_le_one_div_of_le hpos
        (le_mul_of_one_le_right hpos.le
          (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
    have hsumm_c := summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega)
    refine Summable.tsum_lt_tsum (i := (0 : ℤ)) (fun k => ?_) ?_ hsumm_rem hsumm_c
    · have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
      exact one_div_le_one_div_of_le hpos
        (le_mul_of_one_le_right hpos.le
          (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
    · simp only [Int.cast_zero, zero_mul, add_zero]
      have hpos : 0 < a ^ (2 * N) := pow_pos ha0 _
      have hgt : 1 < 1 + (t / a) ^ 2 := by linarith [sq_pos_of_pos (div_pos ht ha0)]
      exact one_div_lt_one_div_of_lt hpos (lt_mul_of_one_lt_right hpos hgt)
  -- Integrability of each term and the remainder against `1 / (exp (2nt) + 1)`
  have hmom_int : ∀ r : ℕ, 1 ≤ r →
      IntegrableOn (fun t : ℝ => t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) (Ioi 0) := by
    intro r hr
    have hdom := integrableOn_pow_mul_exp_neg_Ioi (c := 2 * (n : ℝ)) (by positivity) (2 * r - 1)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (by fun_prop : ContinuousOn (fun t : ℝ => t ^ (2 * r - 1)) (Ioi 0)).div
        (by fun_prop) fun t _ => by positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.norm_of_nonneg (by positivity)]
      calc t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)
          ≤ t ^ (2 * r - 1) / Real.exp (2 * (n : ℝ) * t) :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (by linarith)
        _ = t ^ (2 * r - 1) * Real.exp (-(2 * (n : ℝ)) * t) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have hrem_cont : Continuous remFn := by
    refine continuous_tsum (fun k => ?_)
      (summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega)) (fun k t => ?_)
    · refine continuous_const.div ?_ fun t => ?_
      · fun_prop
      · have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
          rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
        exact (mul_pos hpos (by positivity)).ne'
    · have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le hpos
        (le_mul_of_one_le_right hpos.le (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
  have hrem_int : IntegrableOn (fun t : ℝ =>
      (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t)) (Ioi 0) := by
    have hdom := (hmom_int N (by omega)).const_mul (cSum N)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (continuous_const.div (by fun_prop) fun t => by positivity).mul ?_
      exact (continuous_pow _).mul hrem_cont
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (hrem_pos t ht_pos).le))]
      have hlt := (hrem_lt t ht_pos).le
      have h1 : 0 ≤ t ^ (2 * N - 1) / (Real.exp (2 * (n : ℝ) * t) + 1) := by positivity
      calc (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t)
          = remFn t * (t ^ (2 * N - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) := by ring
        _ ≤ cSum N * (t ^ (2 * N - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) :=
            mul_le_mul_of_nonneg_right hlt h1
  -- Relate each `r`-th integral term to `2 * watsonExpansionTerm r n ν`
  have hterm_eval : ∀ r : ℕ, 1 ≤ r →
      -(4 * (n : ℝ) / Real.pi) *
        ((-1 : ℝ) ^ (r - 1) * cSum r *
          ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) =
      2 * watsonExpansionTerm r n ν := by
    intro r hr
    rw [integral_fermi_dirac_moment (by omega) hr]
    unfold watsonExpansionTerm watsonOddCotangentDeriv
    have hcot := iteratedDeriv_cot_odd_eq_tsum ha0 ha1 hr
    change -(4 * (n : ℝ) / Real.pi) *
      ((-1 : ℝ) ^ (r - 1) * cSum r *
        ((-1 : ℝ) ^ (r - 1) * (1 - 1 / (2 : ℝ) ^ (2 * r - 1)) * Real.pi ^ (2 * r) *
          ((bernoulli (2 * r) : ℚ) : ℝ) / (2 * (2 * (r : ℝ)) * (n : ℝ) ^ (2 * r)))) =
      2 * ((1 - 1 / (2 : ℝ) ^ (2 * r - 1)) * Real.pi ^ (2 * r - 1) *
        ((bernoulli (2 * r) : ℚ) : ℝ) * iteratedDeriv (2 * r - 1) Real.cot a /
        ((Nat.factorial (2 * r) : ℝ) * (n : ℝ) ^ (2 * r - 1)))
    rw [hcot]
    change -(4 * (n : ℝ) / Real.pi) *
      ((-1 : ℝ) ^ (r - 1) * cSum r *
        ((-1 : ℝ) ^ (r - 1) * (1 - 1 / (2 : ℝ) ^ (2 * r - 1)) * Real.pi ^ (2 * r) *
          ((bernoulli (2 * r) : ℚ) : ℝ) / (2 * (2 * (r : ℝ)) * (n : ℝ) ^ (2 * r)))) =
      2 * ((1 - 1 / (2 : ℝ) ^ (2 * r - 1)) * Real.pi ^ (2 * r - 1) *
        ((bernoulli (2 * r) : ℚ) : ℝ) * (-(Nat.factorial (2 * r - 1) : ℝ) * cSum r) /
        ((Nat.factorial (2 * r) : ℝ) * (n : ℝ) ^ (2 * r - 1)))
    have hfac : (Nat.factorial (2 * r) : ℝ) = (2 * (r : ℝ)) * (Nat.factorial (2 * r - 1) : ℝ) := by
      have h1 : 2 * r = (2 * r - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      push_cast
      have : ((2 * r - 1 : ℕ) : ℝ) + 1 = 2 * (r : ℝ) := by
        have : (2 * r - 1 : ℕ) + 1 = 2 * r := by omega
        exact_mod_cast this
      rw [this]
    have hpi_pow : Real.pi ^ (2 * r) = Real.pi * Real.pi ^ (2 * r - 1) := by
      have h1 : 2 * r = (2 * r - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    have hn_pow : (n : ℝ) ^ (2 * r) = (n : ℝ) * (n : ℝ) ^ (2 * r - 1) := by
      have h1 : 2 * r = (2 * r - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    have hsq : ((-1 : ℝ) ^ (r - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hfac_ne : (Nat.factorial (2 * r - 1) : ℝ) ≠ 0 := by positivity
    rw [hfac, hpi_pow, hn_pow]
    field_simp [Real.pi_ne_zero, hn_pos.ne', hr_ne, hfac_ne]
    rw [hsq]
    ring
  -- Define `remainder = I_rem / I_full` and prove `0 < remainder < 1`
  let I_rem : ℝ := ∫ t in Ioi (0 : ℝ),
    (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t)
  let I_full : ℝ := cSum N * ∫ t in Ioi (0 : ℝ),
    t ^ (2 * N - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)
  have hI_rem_pos : 0 < I_rem := by
    have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht => by
      change 0 < t; linarith [ht.1]
    let c0 : ℝ := (1 / (Real.exp (2 * (n : ℝ) * 2) + 1)) *
      (1 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)))
    have hc0 : 0 < c0 := by positivity
    have hlow : ∀ t ∈ Icc (1 : ℝ) 2,
        c0 ≤ (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t) := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have ht2 : t ≤ 2 := ht.2
      have hrem_lb : 1 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)) ≤ remFn t := by
        have hsumm : Summable (fun k : ℤ =>
            1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) * (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2))) := by
          refine Summable.of_nonneg_of_le (fun k => by
            have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
            positivity) (fun k => ?_) (summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega))
          have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
            rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
          exact one_div_le_one_div_of_le hpos
            (le_mul_of_one_le_right hpos.le (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
        have h0 := hsumm.le_tsum (0 : ℤ) fun k _ => by
          have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
          positivity
        simp only [Int.cast_zero, zero_mul, add_zero] at h0
        have h1 : 1 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)) ≤
            1 / (a ^ (2 * N) * (1 + (t / a) ^ 2)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hta : (t / a) ^ 2 ≤ (2 / a) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht2 ha0.le) 2
          nlinarith [pow_pos ha0 (2 * N)]
        exact h1.trans h0
      have hexp_lb : 1 / (Real.exp (2 * (n : ℝ) * 2) + 1) ≤
          1 / (Real.exp (2 * (n : ℝ) * t) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        linarith [Real.exp_le_exp.mpr (show 2 * (n : ℝ) * t ≤ 2 * (n : ℝ) * 2 by nlinarith)]
      have ht_pow : 1 ≤ t ^ (2 * N - 1) := one_le_pow₀ ht1
      have h1 : 1 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)) ≤ t ^ (2 * N - 1) * remFn t := by
        nlinarith [hrem_pos t (by linarith)]
      exact mul_le_mul hexp_lb h1 (by positivity) (by positivity)
    have hIcc : c0 ≤ ∫ t in Icc (1 : ℝ) 2,
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t) := by
      have h1 := setIntegral_mono_on (integrableOn_const (by simp))
        (hrem_int.mono_set hsub) measurableSet_Icc hlow
      simp only [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1), smul_eq_mul] at h1
      linarith
    have hIoi : (∫ t in Icc (1 : ℝ) 2,
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t)) ≤ I_rem := by
      refine setIntegral_mono_set hrem_int ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hrem_pos t ht0).le)
    linarith
  have hI_rem_lt : I_rem < I_full := by
    have hdiff_int : IntegrableOn (fun t : ℝ =>
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) *
          (t ^ (2 * N - 1) * (cSum N - remFn t))) (Ioi 0) := by
      have h1 : (fun t : ℝ =>
          (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t))) =
          fun t => cSum N * (t ^ (2 * N - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) -
            (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t) := by
        ext t; ring
      rw [h1]
      exact ((hmom_int N (by omega)).const_mul (cSum N)).sub hrem_int
    have hdiff_eq : I_full - I_rem = ∫ t in Ioi (0 : ℝ),
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t)) := by
      have h1 : (fun t : ℝ =>
          (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t))) =
          fun t => cSum N * (t ^ (2 * N - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) -
            (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t) := by
        ext t; ring
      rw [h1, integral_sub ((hmom_int N (by omega)).const_mul (cSum N)) hrem_int,
        integral_const_mul]
    suffices hpos : 0 < I_full - I_rem by linarith
    rw [hdiff_eq]
    have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht => by
      change 0 < t; linarith [ht.1]
    let c1 : ℝ := (1 / (Real.exp (2 * (n : ℝ) * 2) + 1)) *
      ((1 / a) ^ 2 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)))
    have hc1 : 0 < c1 := by positivity
    have hlow : ∀ t ∈ Icc (1 : ℝ) 2,
        c1 ≤ (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t)) := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have ht2 : t ≤ 2 := ht.2
      have hdiff_lb : (1 / a) ^ 2 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)) ≤ cSum N - remFn t := by
        have hsumm_c := summable_inv_add_int_mul_pi_pow ha0 ha1 (r := N) (by omega)
        have hsumm_rem : Summable (fun k : ℤ =>
            1 / ((a + (k : ℝ) * Real.pi) ^ (2 * N) * (1 + (t / (a + (k : ℝ) * Real.pi)) ^ 2))) := by
          refine Summable.of_nonneg_of_le (fun k => by
            have : 0 ≤ (a + (k : ℝ) * Real.pi) ^ (2 * N) := Even.pow_nonneg (even_two_mul N) _
            positivity) (fun k => ?_) hsumm_c
          have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
            rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
          exact one_div_le_one_div_of_le hpos
            (le_mul_of_one_le_right hpos.le (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))]))
        have hsub_tsum := hsumm_c.tsum_sub hsumm_rem
        have h0 := (hsumm_c.sub hsumm_rem).le_tsum (0 : ℤ) fun k _ => by
          have hpos : 0 < (a + (k : ℝ) * Real.pi) ^ (2 * N) := by
            rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (add_int_mul_pi_ne_zero ha0 ha1 k)) N
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos
            (le_mul_of_one_le_right hpos.le
              (by linarith [sq_nonneg (t / (a + (k : ℝ) * Real.pi))])))
        simp only [Int.cast_zero, zero_mul, add_zero] at h0
        have h0_eq : 1 / a ^ (2 * N) - 1 / (a ^ (2 * N) * (1 + (t / a) ^ 2)) =
            (t / a) ^ 2 / (a ^ (2 * N) * (1 + (t / a) ^ 2)) := by
          have hden1 : a ^ (2 * N) ≠ 0 := by positivity
          have hden2 : 1 + (t / a) ^ 2 ≠ 0 := by positivity
          field_simp [hden1, hden2]; ring
        have h1 : (1 / a) ^ 2 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)) ≤
            (t / a) ^ 2 / (a ^ (2 * N) * (1 + (t / a) ^ 2)) := by
          have hnum : (1 / a) ^ 2 ≤ (t / a) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht1 ha0.le) 2
          have hden : a ^ (2 * N) * (1 + (t / a) ^ 2) ≤ a ^ (2 * N) * (1 + (2 / a) ^ 2) := by
            have hta : (t / a) ^ 2 ≤ (2 / a) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht2 ha0.le) 2
            nlinarith [pow_pos ha0 (2 * N)]
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        dsimp only [cSum, remFn]
        rw [← hsub_tsum]
        linarith [h0, h0_eq, h1]
      have hexp_lb : 1 / (Real.exp (2 * (n : ℝ) * 2) + 1) ≤
          1 / (Real.exp (2 * (n : ℝ) * t) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        linarith [Real.exp_le_exp.mpr (show 2 * (n : ℝ) * t ≤ 2 * (n : ℝ) * 2 by nlinarith)]
      have ht_pow : 1 ≤ t ^ (2 * N - 1) := one_le_pow₀ ht1
      have h1 : (1 / a) ^ 2 / (a ^ (2 * N) * (1 + (2 / a) ^ 2)) ≤
          t ^ (2 * N - 1) * (cSum N - remFn t) := by
        nlinarith [hrem_lt t (by linarith)]
      exact mul_le_mul hexp_lb h1 (by positivity) (by positivity)
    have hIcc : c1 ≤ ∫ t in Icc (1 : ℝ) 2,
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t)) := by
      have h1 := setIntegral_mono_on (integrableOn_const (by simp))
        (hdiff_int.mono_set hsub) measurableSet_Icc hlow
      simp only [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1), smul_eq_mul] at h1
      linarith
    have hIoi : (∫ t in Icc (1 : ℝ) 2,
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t))) ≤
        ∫ t in Ioi (0 : ℝ),
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * (cSum N - remFn t)) := by
      refine setIntegral_mono_set hdiff_int ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      exact mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (hrem_lt t ht0).le))
    linarith
  have hI_full_pos : 0 < I_full := lt_trans hI_rem_pos hI_rem_lt
  refine ⟨I_rem / I_full, div_pos hI_rem_pos hI_full_pos,
    (div_lt_one hI_full_pos).mpr hI_rem_lt, ?_⟩
  have hint_id := watsonCosSum_add_log_eq_integral hn hνpos hνmax
  have hsplit_int : (∫ t in Ioi (0 : ℝ),
      (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) *
        (Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * a)))) =
      (∑ r ∈ Finset.Icc 1 (N - 1),
        (-1 : ℝ) ^ (r - 1) * cSum r *
          ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) +
      (-1 : ℝ) ^ (N - 1) * I_rem := by
    have hcongr : (∫ t in Ioi (0 : ℝ),
        (1 / (Real.exp (2 * (n : ℝ) * t) + 1)) *
          (Real.sinh (2 * t) / (Real.cosh (2 * t) - Real.cos (2 * a)))) =
        ∫ t in Ioi (0 : ℝ),
          ((∑ r ∈ Finset.Icc 1 (N - 1),
            (-1 : ℝ) ^ (r - 1) * cSum r *
              (t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1))) +
          (-1 : ℝ) ^ (N - 1) *
            ((1 / (Real.exp (2 * (n : ℝ) * t) + 1)) * (t ^ (2 * N - 1) * remFn t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hpoint t ht, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by ring
      · ring
    rw [hcongr, integral_add
      (integrableOn_finset_sum _ fun r hr => (hmom_int r (Finset.mem_Icc.mp hr).1).const_mul _)
      (hrem_int.const_mul _),
      setIntegral_finset_sum _ fun r hr => (hmom_int r (Finset.mem_Icc.mp hr).1).const_mul _,
      integral_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => integral_const_mul _ _
  have h2a : 2 * a = 2 * Real.pi * (ν : ℝ) / (n : ℝ) := by simp only [a]; ring
  rw [← h2a, hsplit_int] at hint_id
  have hsum_eval : -(4 * (n : ℝ) / Real.pi) *
      (∑ r ∈ Finset.Icc 1 (N - 1),
        (-1 : ℝ) ^ (r - 1) * cSum r *
          ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (2 * (n : ℝ) * t) + 1)) =
      2 * (∑ r ∈ Finset.Icc 1 (N - 1), watsonExpansionTerm r n ν) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => hterm_eval r (Finset.mem_Icc.mp hr).1
  have hrem_eval : -(4 * (n : ℝ) / Real.pi) * ((-1 : ℝ) ^ (N - 1) * I_rem) =
      2 * (I_rem / I_full) * watsonExpansionTerm N n ν := by
    have hN_eval := hterm_eval N (by omega)
    have h1 : -(4 * (n : ℝ) / Real.pi) * ((-1 : ℝ) ^ (N - 1) * I_full) =
        2 * watsonExpansionTerm N n ν := by
      simpa [I_full, mul_assoc] using hN_eval
    calc -(4 * (n : ℝ) / Real.pi) * ((-1 : ℝ) ^ (N - 1) * I_rem)
        = (I_rem / I_full) * (-(4 * (n : ℝ) / Real.pi) * ((-1 : ℝ) ^ (N - 1) * I_full)) := by
          field_simp [hI_full_pos.ne']
      _ = (I_rem / I_full) * (2 * watsonExpansionTerm N n ν) := by rw [h1]
      _ = 2 * (I_rem / I_full) * watsonExpansionTerm N n ν := by ring
  linarith [hint_id, hsum_eval, hrem_eval]

/--
**Complete asymptotic expansion of Watson's alternating cosecant sum.** For natural numbers $N$
and $n$ let $C_n = \sum_{l=1}^{n-1} (-1)^{l+1} / \sin(\pi l / n)$ and
$$
M_N(n) = \frac{2 n \log 2}{\pi} + 2 \sum_{r=1}^{N-1}
\frac{(-1)^{r+1} (2^{2r-1} - 1)(2^{2r} - 1) \pi^{2r-1} B_{2r}^2}{r \, (2r)! \, n^{2r-1}},
$$
where $B_{2r}$ is the $2r$-th Bernoulli number. For every $N \ge 2$ there is a real constant
$K \ge 0$ such that for every even $n \ge 2$,
$$
|C_n - M_N(n)| \le \frac{K}{n^{2N-1}}.
$$
In other words, $C_n = M_N(n) + O(n^{1-2N})$ as $n \to \infty$ through even values.

Source: Iaroslav V. Blagouchine, *On a Generalization of Watson’s Trigonometric Sum (On Dowker’s Sum
of Order One Half)*, INTEGERS 25 (2025), Article A30, Corollary 2.
-/
public theorem watson_alternating_complete_asymptotic (N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Even n → 2 ≤ n →
      |watsonAlternatingCosecantSum n - watsonAlternatingMain N n| ≤
        K / (n : ℝ) ^ (2 * N - 1) := by
  let K : ℝ := 2 * |(1 - 1 / (2 : ℝ) ^ (2 * N - 1)) * Real.pi ^ (2 * N - 1) *
    ((bernoulli (2 * N) : ℚ) : ℝ) * iteratedDeriv (2 * N - 1) Real.cot (Real.pi / 2) /
    (Nat.factorial (2 * N) : ℝ)|
  refine ⟨K, by positivity, fun n hn_even hn => ?_⟩
  obtain ⟨m, rfl⟩ := hn_even
  have hm1 : 1 ≤ m := by omega
  have h2m : m + m = 2 * m := by omega
  have hνmax : m ≤ (m + m) - 1 := by omega
  obtain ⟨lam, hlam0, hlam1, hcos⟩ :=
    watson_cos_sum_almost_asymptotic (m + m) m N hn hN hm1 hνmax
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hangle : Real.pi * (m : ℝ) / ((m + m : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; field_simp [hm_pos.ne']; ring
  -- Show `watsonCosSum (m + m) m = -watsonAlternatingCosecantSum (m + m)`
  have hcos_alt : watsonCosSum (m + m) m = -watsonAlternatingCosecantSum (m + m) := by
    unfold watsonCosSum watsonAlternatingCosecantSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : 2 * Real.pi * (m : ℝ) * (l : ℝ) / ((m + m : ℕ) : ℝ) = (l : ℕ) * Real.pi := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [h1, Real.cos_nat_mul_pi, pow_succ]
    ring
  -- Show each expansion term at `ν = m` is minus the corresponding term of `watsonAlternatingMain`
  have hterm_alt : ∀ r ∈ Finset.Icc 1 (N - 1),
      watsonExpansionTerm r (m + m) m =
      -((-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) *
          ((2 : ℝ) ^ (2 * r) - 1) * Real.pi ^ (2 * r - 1) *
          (((bernoulli (2 * r) : ℚ) : ℝ) ^ 2) /
        ((r : ℝ) * (Nat.factorial (2 * r) : ℝ) * ((m + m : ℕ) : ℝ) ^ (2 * r - 1))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    unfold watsonExpansionTerm watsonOddCotangentDeriv
    rw [hangle, iteratedDeriv_cot_odd_pi_div_two hr1]
    have hpow2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
      have h1 : 2 * r = (2 * r - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    have hsign : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r - 1) := by
      have h1 : r + 1 = (r - 1) + 2 := by omega
      rw [h1, pow_add, neg_one_sq, mul_one]
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have h2ne : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
    have hfac_ne : (Nat.factorial (2 * r) : ℝ) ≠ 0 := by positivity
    have hmn_ne : ((m + m : ℕ) : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
    rw [hsign, hpow2]
    field_simp [hr_ne, h2ne, hfac_ne, hmn_ne]
  have hmain_eq : watsonAlternatingCosecantSum (m + m) - watsonAlternatingMain N (m + m) =
      -(2 * lam * watsonExpansionTerm N (m + m) m) := by
    unfold watsonAlternatingMain
    rw [hangle, Real.sin_pi_div_two, mul_one] at hcos
    have hsum_neg : ∑ r ∈ Finset.Icc 1 (N - 1), watsonExpansionTerm r (m + m) m =
        -(∑ r ∈ Finset.Icc 1 (N - 1),
          (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) *
            ((2 : ℝ) ^ (2 * r) - 1) * Real.pi ^ (2 * r - 1) *
            (((bernoulli (2 * r) : ℚ) : ℝ) ^ 2) /
          ((r : ℝ) * (Nat.factorial (2 * r) : ℝ) * ((m + m : ℕ) : ℝ) ^ (2 * r - 1))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hterm_alt
    rw [hcos_alt, hsum_neg] at hcos
    have hlog_eq : (2 * ((m + m : ℕ) : ℝ) / Real.pi) * Real.log 2 =
        2 * ((m + m : ℕ) : ℝ) * Real.log 2 / Real.pi := by ring
    linarith [hcos, hlog_eq]
  rw [hmain_eq, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hlam0]
  have htermN : |watsonExpansionTerm N (m + m) m| =
      |(1 - 1 / (2 : ℝ) ^ (2 * N - 1)) * Real.pi ^ (2 * N - 1) *
        ((bernoulli (2 * N) : ℚ) : ℝ) * iteratedDeriv (2 * N - 1) Real.cot (Real.pi / 2) /
        (Nat.factorial (2 * N) : ℝ)| / ((m + m : ℕ) : ℝ) ^ (2 * N - 1) := by
    unfold watsonExpansionTerm watsonOddCotangentDeriv
    rw [hangle, ← div_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + m : ℕ) : ℝ) ^ (2 * N - 1))]
  rw [htermN]
  dsimp only [K]
  have hnonneg : 0 ≤ |(1 - 1 / (2 : ℝ) ^ (2 * N - 1)) * Real.pi ^ (2 * N - 1) *
      ((bernoulli (2 * N) : ℚ) : ℝ) * iteratedDeriv (2 * N - 1) Real.cot (Real.pi / 2) /
      (Nat.factorial (2 * N) : ℝ)| / ((m + m : ℕ) : ℝ) ^ (2 * N - 1) := by positivity
  calc 2 * lam * (|(1 - 1 / (2 : ℝ) ^ (2 * N - 1)) * Real.pi ^ (2 * N - 1) *
          ((bernoulli (2 * N) : ℚ) : ℝ) * iteratedDeriv (2 * N - 1) Real.cot (Real.pi / 2) /
          (Nat.factorial (2 * N) : ℝ)| / ((m + m : ℕ) : ℝ) ^ (2 * N - 1))
      ≤ 2 * 1 * (|(1 - 1 / (2 : ℝ) ^ (2 * N - 1)) * Real.pi ^ (2 * N - 1) *
          ((bernoulli (2 * N) : ℚ) : ℝ) * iteratedDeriv (2 * N - 1) Real.cot (Real.pi / 2) /
          (Nat.factorial (2 * N) : ℝ)| / ((m + m : ℕ) : ℝ) ^ (2 * N - 1)) := by
        nlinarith [hlam1, hnonneg]
    _ = 2 * |(1 - 1 / (2 : ℝ) ^ (2 * N - 1)) * Real.pi ^ (2 * N - 1) *
          ((bernoulli (2 * N) : ℚ) : ℝ) * iteratedDeriv (2 * N - 1) Real.cot (Real.pi / 2) /
          (Nat.factorial (2 * N) : ℝ)| / ((m + m : ℕ) : ℝ) ^ (2 * N - 1) := by ring

end

end MetaMathlibExt

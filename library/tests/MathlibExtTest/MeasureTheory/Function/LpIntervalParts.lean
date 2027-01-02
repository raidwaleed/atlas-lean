/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.LpIntervalParts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory Set
open scoped ENNReal

-- At the infinite exponent the upper part still scales by zero, and the lower bound on
-- the infimum uses the same operator norm.
example {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} (L : Lp ℝ ∞ μ →L[ℝ] ℝ)
    {f : Lp ℝ ∞ μ} (hf : 0 ≤ f) :
    sSup (L '' Icc 0 ((0 : ℝ) • f)) = 0 ∧ -sInf (L '' Icc 0 f) ≤ ‖L‖ * ‖f‖ := by
  have h := (Lp.orderInterval_functional_parts L hf hf (le_refl (0 : ℝ))).2
  exact ⟨((h _ (Or.inl rfl)).2.2.2).trans (zero_mul _), (h _ (Or.inr rfl)).2.1⟩

-- The negative integral against a unit point mass has a nonzero negative part.
example :
    let μ := Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))
    let f := Lp.const 1 μ (1 : ℝ)
    let L : Lp ℝ 1 μ →L[ℝ] ℝ := -L1.integralCLM
    let N := fun x => -sInf (L '' Icc 0 x)
    N f = 1 ∧ N (f + f) = 2 ∧ N ((2 : ℝ) • f) = 2 := by
  intro μ f L N
  have hf : 0 ≤ f := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_const 1 μ (1 : ℝ)] with x hx
    rw [hx]
    exact zero_le_one
  have hL (g : Lp ℝ 1 μ) : L g = -∫ x, g x ∂μ := by
    unfold L
    rw [neg_apply, ← L1.integral_eq, L1.integral_eq_integral]
  have hLf : L f = -1 := by
    rw [hL, integral_congr_ae (Lp.coeFn_const 1 μ (1 : ℝ))]
    exact congrArg Neg.neg (integral_dirac _ _)
  have hP : IsGreatest (L '' Icc 0 f) 0 := by
    refine ⟨⟨0, ⟨le_rfl, hf⟩, map_zero L⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [hL]
    exact neg_nonpos.mpr (integral_nonneg_of_ae ((Lp.coeFn_nonneg _).mpr hg.1))
  obtain ⟨hd, ha⟩ := Lp.orderInterval_functional_parts L hf hf (show (0 : ℝ) ≤ 2 by norm_num)
  change L f = sSup (L '' Icc 0 f) - N f at hd
  rw [hLf, hP.csSup_eq, zero_sub, neg_inj] at hd
  obtain ⟨_, _, hadd, hscale⟩ := ha N (Or.inr rfl)
  exact ⟨hd.symm, by rw [hadd, ← hd, one_add_one_eq_two], by rw [hscale, ← hd, mul_one]⟩

-- The finite-exponent Radon result applies to Lebesgue measure at the endpoint p = 1.
example {n : ℕ} (L : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ)
    {f : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : 0 ≤ f) :
    L f = sSup (L '' Icc 0 f) - -sInf (L '' Icc 0 f) :=
  (Lp.orderInterval_functional_parts_of_regular L inferInstance ENNReal.one_lt_top hf hf
    (le_refl (0 : ℝ))).1

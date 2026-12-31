/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ConditionalConstructionOfACalibratedTreePrior
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped ENNReal
open Domains.Biology.Phylogenetics.ConditionalConstructionOfACalibratedTreePrior

-- Toy trees are pairs `(x, b)`: the calibrated age `x ∈ [0, 3)` and one of two topologies
-- `b : Bool`. The prior draws the age from the non-constant step density `fT = (1/2, 1/4, 1/4)`
-- on `[0,1), [1,2), [2,3)`, then the topology `true` with age-dependent probability
-- `pA = (5/8, 1/8, 5/8)`, so the within-fiber odds are `5:3`, `1:7`, `5:3`. Both topologies
-- have prior weight `1/2`. The calibration density is `ρT = (1/4, 1/4, 1/2)`.

private noncomputable abbrev μG : Measure (ℝ × Bool) :=
  (volume : Measure ℝ).prod (Measure.count : Measure Bool)

private noncomputable def e : ℝ≥0∞ := 8⁻¹

private lemma he0 : e ≠ 0 := show (8 : ℝ≥0∞)⁻¹ ≠ 0 from ENNReal.inv_ne_zero.2 (by norm_num)

private lemma het : e ≠ ∞ := show (8 : ℝ≥0∞)⁻¹ ≠ ∞ from ENNReal.inv_ne_top.2 (by norm_num)

private lemma h8 : 8 * e = 1 :=
  show (8 : ℝ≥0∞) * 8⁻¹ = 1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma ke_ne_zero {k : ℝ≥0∞} (hk : k ≠ 0) : k * e ≠ 0 := mul_ne_zero hk he0

private lemma ke_ne_top {k : ℝ≥0∞} (hk : k ≠ ∞) : k * e ≠ ∞ := ENNReal.mul_ne_top hk het

-- Two weights `a e` and `b e` with `a + b = 8` split `k` exactly.
private lemma sum8 {a b : ℝ≥0∞} (k : ℝ≥0∞) (h : a + b = 8) : a * e * k + b * e * k = k := by
  rw [← add_mul, ← add_mul, h, h8, one_mul]

-- The step function with values `a, b, c` on `[0,1), [1,2), [2,3)` and `0` elsewhere.
private noncomputable def step (a b c : ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (Ico (0 : ℝ) 1).indicator (fun _ => a) + (Ico (1 : ℝ) 2).indicator (fun _ => b) +
    (Ico (2 : ℝ) 3).indicator (fun _ => c)

private lemma measurable_step (a b c : ℝ≥0∞) : Measurable (step a b c) :=
  ((measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Ico)).add
      (measurable_const.indicator measurableSet_Ico)

private lemma step_mem0 {a b c : ℝ≥0∞} {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) : step a b c x = a := by
  have h1 : x ∉ Ico (1 : ℝ) 2 := fun h' => by linarith [h.2, h'.1]
  have h2 : x ∉ Ico (2 : ℝ) 3 := fun h' => by linarith [h.2, h'.1]
  simp [step, indicator_of_mem h, indicator_of_notMem h1, indicator_of_notMem h2]

private lemma step_mem1 {a b c : ℝ≥0∞} {x : ℝ} (h : x ∈ Ico (1 : ℝ) 2) : step a b c x = b := by
  have h0 : x ∉ Ico (0 : ℝ) 1 := fun h' => by linarith [h.1, h'.2]
  have h2 : x ∉ Ico (2 : ℝ) 3 := fun h' => by linarith [h.2, h'.1]
  simp [step, indicator_of_mem h, indicator_of_notMem h0, indicator_of_notMem h2]

private lemma step_mem2 {a b c : ℝ≥0∞} {x : ℝ} (h : x ∈ Ico (2 : ℝ) 3) : step a b c x = c := by
  have h0 : x ∉ Ico (0 : ℝ) 1 := fun h' => by linarith [h.1, h'.2]
  have h1 : x ∉ Ico (1 : ℝ) 2 := fun h' => by linarith [h.1, h'.2]
  simp [step, indicator_of_mem h, indicator_of_notMem h0, indicator_of_notMem h1]

private lemma step_out {a b c : ℝ≥0∞} {x : ℝ} (h : x ∉ Ico (0 : ℝ) 3) : step a b c x = 0 := by
  have h0 : x ∉ Ico (0 : ℝ) 1 := fun h' => h ⟨h'.1, by linarith [h'.2]⟩
  have h1 : x ∉ Ico (1 : ℝ) 2 := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have h2 : x ∉ Ico (2 : ℝ) 3 := fun h' => h ⟨by linarith [h'.1], h'.2⟩
  simp [step, indicator_of_notMem h0, indicator_of_notMem h1, indicator_of_notMem h2]

private lemma band (x : ℝ) :
    x ∈ Ico (0 : ℝ) 1 ∨ x ∈ Ico (1 : ℝ) 2 ∨ x ∈ Ico (2 : ℝ) 3 ∨ x ∉ Ico (0 : ℝ) 3 := by
  by_cases h0 : x ∈ Ico (0 : ℝ) 3
  · rcases lt_or_ge x 1 with h1 | h1
    · exact Or.inl ⟨h0.1, h1⟩
    · rcases lt_or_ge x 2 with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h0.2⟩))
  · exact Or.inr (Or.inr (Or.inr h0))

private lemma step_mul (a b c a' b' c' : ℝ≥0∞) (x : ℝ) :
    step a b c x * step a' b' c' x = step (a * a') (b * b') (c * c') x := by
  rcases band x with h | h | h | h
  · simp only [step_mem0 h]
  · simp only [step_mem1 h]
  · simp only [step_mem2 h]
  · simp only [step_out h, mul_zero]

private lemma lintegral_step (a b c : ℝ≥0∞) : ∫⁻ x, step a b c x = a + b + c := by
  simp only [step, Pi.add_apply]
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ico),
    lintegral_add_right _ (measurable_const.indicator measurableSet_Ico),
    lintegral_indicator_const measurableSet_Ico, lintegral_indicator_const measurableSet_Ico,
    lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
    Real.volume_Ico]
  norm_num

private lemma setLIntegral_step0 (a b c : ℝ≥0∞) : ∫⁻ x in Ico (0 : ℝ) 1, step a b c x = a := by
  rw [setLIntegral_congr_fun measurableSet_Ico (fun x hx => step_mem0 hx), setLIntegral_const,
    Real.volume_Ico]
  norm_num

private noncomputable def fT : ℝ → ℝ≥0∞ := step (4 * e) (2 * e) (2 * e)
private noncomputable def ρT : ℝ → ℝ≥0∞ := step (2 * e) (2 * e) (4 * e)
private noncomputable def pA : ℝ → ℝ≥0∞ := step (5 * e) (1 * e) (5 * e)
private noncomputable def pB : ℝ → ℝ≥0∞ := step (3 * e) (7 * e) (3 * e)

private lemma hfTm : Measurable fT := measurable_step _ _ _
private lemma hρTm : Measurable ρT := measurable_step _ _ _
private lemma hpA : Measurable pA := measurable_step _ _ _
private lemma hpB : Measurable pB := measurable_step _ _ _

-- The prior density: the age density times the age-dependent topology probability.
private noncomputable def fG (g : ℝ × Bool) : ℝ≥0∞ :=
  (if g.2 then pA g.1 else pB g.1) * fT g.1

private lemma fG_true (x : ℝ) : fG (x, true) = pA x * fT x := rfl

private lemma fG_false (x : ℝ) : fG (x, false) = pB x * fT x := rfl

private lemma hfGm : Measurable fG := by
  unfold fG
  exact (Measurable.ite (measurable_snd (measurableSet_singleton true))
    (hpA.comp measurable_fst) (hpB.comp measurable_fst)).mul (hfTm.comp measurable_fst)

-- Integrating over the product of Lebesgue measure and counting measure on topologies.
private lemma lintegral_G {F : ℝ × Bool → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂μG = ∫⁻ x, (F (x, true) + F (x, false)) := by
  rw [lintegral_prod F hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_count, tsum_fintype, Fintype.sum_bool]

-- The weight of topology `b` under the density `F`.
private lemma weight_eq {F : ℝ × Bool → ℝ≥0∞} (hF : Measurable F) (b : Bool) :
    (μG.withDensity F) (Prod.snd ⁻¹' {b}) = ∫⁻ x, F (x, b) := by
  have hs : Prod.snd ⁻¹' ({b} : Set Bool) = (univ : Set ℝ) ×ˢ {b} := by ext; simp
  rw [withDensity_apply _ (measurable_snd (measurableSet_singleton b)), hs,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod F hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_singleton, Measure.count_singleton, mul_one]

private lemma hsum (x : ℝ) : fG (x, true) + fG (x, false) = fT x := by
  rw [fG_true, fG_false]
  rcases band x with h | h | h | h
  · simp only [pA, pB, fT, step_mem0 h]; exact sum8 _ (by norm_num)
  · simp only [pA, pB, fT, step_mem1 h]; exact sum8 _ (by norm_num)
  · simp only [pA, pB, fT, step_mem2 h]; exact sum8 _ (by norm_num)
  · simp only [pA, pB, fT, step_out h, mul_zero, add_zero]

private lemma hfT1 : ∫⁻ x, fT x = 1 := by
  simp only [fT, lintegral_step]
  rw [← h8]
  ring

private lemma hρT1 : ∫⁻ x, ρT x = 1 := by
  simp only [ρT, lintegral_step]
  rw [← h8]
  ring

private lemma hfG1 : ∫⁻ g, fG g ∂μG = 1 := by
  rw [lintegral_G hfGm, ← hfT1]
  exact lintegral_congr hsum

private lemma hfT : (μG.withDensity fG).map Prod.fst = volume.withDensity fT := by
  ext s hs
  have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set Bool) := by ext; simp
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, hset, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hfGm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
  exact hsum x

private lemma hsupp : ∀ᵐ x, fT x = 0 → ρT x = 0 := by
  refine ae_of_all _ fun x hx => ?_
  rcases band x with h | h | h | h
  · simp only [fT, step_mem0 h] at hx; exact absurd hx (ke_ne_zero (by norm_num))
  · simp only [fT, step_mem1 h] at hx; exact absurd hx (ke_ne_zero (by norm_num))
  · simp only [fT, step_mem2 h] at hx; exact absurd hx (ke_ne_zero (by norm_num))
  · simp only [ρT, step_out h]

-- Where `fT` is positive it is finite, so the conditional density is `pb x * ρT x`.
private lemma hcancel (x : ℝ) : fT x * (ρT x / fT x) = ρT x := by
  rcases band x with h | h | h | h
  · simp only [fT, ρT, step_mem0 h]
    exact ENNReal.mul_div_cancel (ke_ne_zero (by norm_num)) (ke_ne_top (by norm_num))
  · simp only [fT, ρT, step_mem1 h]
    exact ENNReal.mul_div_cancel (ke_ne_zero (by norm_num)) (ke_ne_top (by norm_num))
  · simp only [fT, ρT, step_mem2 h]
    exact ENNReal.mul_div_cancel (ke_ne_zero (by norm_num)) (ke_ne_top (by norm_num))
  · simp only [fT, ρT, step_out h, zero_mul]

private lemma ρG_true (x : ℝ) :
    conditionalCalibratedPrior fG Prod.fst fT ρT (x, true) = pA x * ρT x := by
  rw [show conditionalCalibratedPrior fG Prod.fst fT ρT (x, true) =
    pA x * fT x * (ρT x / fT x) from rfl, mul_assoc, hcancel]

private lemma ρG_false (x : ℝ) :
    conditionalCalibratedPrior fG Prod.fst fT ρT (x, false) = pB x * ρT x := by
  rw [show conditionalCalibratedPrior fG Prod.fst fT ρT (x, false) =
    pB x * fT x * (ρT x / fT x) from rfl, mul_assoc, hcancel]

local notation "SPEC" =>
  conditionalCalibratedPrior_spec μG hfGm hfG1 measurable_fst hfTm hfT hρTm hρT1 hsupp

private lemma hm_cond : Measurable (conditionalCalibratedPrior fG Prod.fst fT ρT) :=
  hfGm.mul ((hρTm.comp measurable_fst).div (hfTm.comp measurable_fst))

private lemma hm_prod : Measurable fun g : ℝ × Bool => fG g * ρT g.1 :=
  hfGm.mul (hρTm.comp measurable_fst)

-- The normalizing constant of the multiplicative product: `Z = 20 e² = 5/16`.
private lemma hZ : ∫⁻ g, fG g * ρT g.1 ∂μG = 20 * e ^ 2 := by
  rw [lintegral_G hm_prod]
  calc ∫⁻ x, (fG (x, true) * ρT (x, true).1 + fG (x, false) * ρT (x, false).1)
      = ∫⁻ x, fT x * ρT x := lintegral_congr fun x =>
        (show fG (x, true) * ρT x + fG (x, false) * ρT x = fT x * ρT x by
          rw [← add_mul, hsum])
    _ = 20 * e ^ 2 := by
      simp only [fT, ρT, step_mul, lintegral_step]
      ring

private lemma hZ0 : (20 : ℝ≥0∞) * e ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ he0)

private lemma hZt : (20 : ℝ≥0∞) * e ^ 2 ≠ ∞ :=
  ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top het)

private lemma hhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-! ### The main theorem on this prior -/

-- The calibrated prior is a probability density.
example : ∫⁻ g, conditionalCalibratedPrior fG Prod.fst fT ρT g ∂μG = 1 := SPEC.1

-- (I): the calibrated age has density `ρT`, so `[0, 1)` now has mass `1/4` instead of `1/2`.
example : (μG.withDensity (conditionalCalibratedPrior fG Prod.fst fT ρT)).map Prod.fst =
    volume.withDensity ρT := SPEC.2.1

example : ((μG.withDensity (conditionalCalibratedPrior fG Prod.fst fT ρT)).map Prod.fst)
      (Ico 0 1) = 2 * e ∧
    ((μG.withDensity fG).map Prod.fst) (Ico 0 1) = 4 * e := by
  constructor
  · rw [SPEC.2.1, withDensity_apply _ measurableSet_Ico]
    exact setLIntegral_step0 _ _ _
  · rw [hfT, withDensity_apply _ measurableSet_Ico]
    exact setLIntegral_step0 _ _ _

-- (II): the two topologies at age `1/2` have unequal prior odds `5:3`, and keep them.
example : fG (1 / 2, true) / fG (1 / 2, false) = 5 / 3 := by
  rw [fG_true, fG_false]
  simp only [pA, pB, fT, step_mem0 hhalf]
  rw [show (5 : ℝ≥0∞) * e * (4 * e) = 5 * (e * (4 * e)) by ring,
    show (3 : ℝ≥0∞) * e * (4 * e) = 3 * (e * (4 * e)) by ring]
  exact ENNReal.mul_div_mul_right _ _ (mul_ne_zero he0 (ke_ne_zero (by norm_num)))
    (ENNReal.mul_ne_top het (ke_ne_top (by norm_num)))

example : conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, true) * fG (1 / 2, false) =
    conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, false) * fG (1 / 2, true) :=
  SPEC.2.2.1 _ _ rfl

example : conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, true) /
      conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, false) =
    fG (1 / 2, true) / fG (1 / 2, false) := by
  have hv : conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, false) = 3 * e * (2 * e) := by
    rw [ρG_false]
    simp only [pB, ρT, step_mem0 hhalf]
  have h0 : conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, false) ≠ 0 := by
    rw [hv]; exact mul_ne_zero (ke_ne_zero (by norm_num)) (ke_ne_zero (by norm_num))
  have ht : conditionalCalibratedPrior fG Prod.fst fT ρT (1 / 2, false) ≠ ∞ := by
    rw [hv]; exact ENNReal.mul_ne_top (ke_ne_top (by norm_num)) (ke_ne_top (by norm_num))
  exact (SPEC.2.2.2.1 (1 / 2, true) (1 / 2, false) rfl h0 ht).2.2

-- Contrast: the product's age marginal is `fT * ρT`, and normalized by `Z` it is
-- `fT * ρT / Z`, which is not proportional to `ρT`: `ρT` is equal at ages `1/2` and `3/2`,
-- but `fT * ρT / Z` is not.
example : (μG.withDensity (fun g => fG g * ρT g.1)).map Prod.fst =
    volume.withDensity (fun x => fT x * ρT x) := SPEC.2.2.2.2.1

example : ∫⁻ g, fG g * ρT g.1 / (20 * e ^ 2) ∂μG = 1 ∧
    (μG.withDensity (fun g => fG g * ρT g.1 / (20 * e ^ 2))).map Prod.fst =
      volume.withDensity (fun x => fT x * ρT x / (20 * e ^ 2)) :=
  (SPEC.2.2.2.2.2.1 _ hZ hZ0 hZt).2

example : ρT (1 / 2) = ρT (3 / 2) ∧
    fT (1 / 2) * ρT (1 / 2) / (20 * e ^ 2) ≠ fT (3 / 2) * ρT (3 / 2) / (20 * e ^ 2) := by
  have h32 : (3 / 2 : ℝ) ∈ Ico (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun h => ?_⟩
  · simp only [ρT, step_mem0 hhalf, step_mem1 h32]
  · simp only [fT, ρT, step_mem0 hhalf, step_mem1 h32] at h
    rw [div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_left_inj (ENNReal.inv_ne_zero.2 hZt) (ENNReal.inv_ne_top.2 hZ0),
      show (4 : ℝ≥0∞) * e * (2 * e) = 8 * e ^ 2 by ring,
      show (2 : ℝ≥0∞) * e * (2 * e) = 4 * e ^ 2 by ring,
      ENNReal.mul_left_inj (pow_ne_zero _ he0) (ENNReal.pow_ne_top het)] at h
    norm_num at h

/-! ### Topology weights: uniform under `fG`, distorted by the product, kept by Eq. 4 -/

example : (μG.withDensity fG) (Prod.snd ⁻¹' {true}) =
    (μG.withDensity fG) (Prod.snd ⁻¹' {false}) := by
  rw [weight_eq hfGm, weight_eq hfGm]
  simp only [fG_true, fG_false, pA, pB, fT, step_mul, lintegral_step]
  ring

example : (μG.withDensity (conditionalCalibratedPrior fG Prod.fst fT ρT)) (Prod.snd ⁻¹' {true}) =
    (μG.withDensity (conditionalCalibratedPrior fG Prod.fst fT ρT)) (Prod.snd ⁻¹' {false}) := by
  rw [weight_eq hm_cond, weight_eq hm_cond]
  simp only [ρG_true, ρG_false]
  simp only [pA, pB, ρT, step_mul, lintegral_step]
  ring

private lemma hprodTrue :
    (μG.withDensity (fun g => fG g * ρT g.1)) (Prod.snd ⁻¹' {true}) = 84 * e ^ 3 := by
  rw [weight_eq hm_prod]
  simp only [fG_true, pA, fT, ρT, step_mul, lintegral_step]
  ring

private lemma hprodFalse :
    (μG.withDensity (fun g => fG g * ρT g.1)) (Prod.snd ⁻¹' {false}) = 76 * e ^ 3 := by
  rw [weight_eq hm_prod]
  simp only [fG_false, pB, fT, ρT, step_mul, lintegral_step]
  ring

private lemma h84 : (84 : ℝ≥0∞) * e ^ 3 ≠ 76 * e ^ 3 := by
  rw [Ne, ENNReal.mul_left_inj (pow_ne_zero _ he0) (ENNReal.pow_ne_top het)]
  norm_num

-- The unnormalized product weighs the topologies `84 : 76`.
example : (μG.withDensity (fun g => fG g * ρT g.1)) (Prod.snd ⁻¹' {true}) ≠
    (μG.withDensity (fun g => fG g * ρT g.1)) (Prod.snd ⁻¹' {false}) := by
  rw [hprodTrue, hprodFalse]
  exact h84

-- So does the normalized product, a probability density by the main theorem.
example : (μG.withDensity (fun g => fG g * ρT g.1 / (20 * e ^ 2))) (Prod.snd ⁻¹' {true}) ≠
    (μG.withDensity (fun g => fG g * ρT g.1 / (20 * e ^ 2))) (Prod.snd ⁻¹' {false}) := by
  have hm : Measurable fun g : ℝ × Bool => fG g * ρT g.1 / (20 * e ^ 2) := hm_prod.div_const _
  have hw (b : Bool) : (μG.withDensity (fun g => fG g * ρT g.1 / (20 * e ^ 2)))
      (Prod.snd ⁻¹' {b}) = (μG.withDensity (fun g => fG g * ρT g.1)) (Prod.snd ⁻¹' {b}) *
        (20 * e ^ 2)⁻¹ := by
    rw [weight_eq hm, weight_eq hm_prod]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hZ0)
  rw [hw, hw, hprodTrue, hprodFalse, Ne,
    ENNReal.mul_left_inj (ENNReal.inv_ne_zero.2 hZt) (ENNReal.inv_ne_top.2 hZ0)]
  exact h84

/-! ### Yule special case: a specified taxon attaches at age with density `2 λ exp(-2 λ x)` -/

private noncomputable def yule : Phylogenetics.Reconstructed.Parameters :=
  ⟨3, 0, ⟨1, zero_lt_one, le_rfl⟩, le_rfl, by norm_num⟩

example {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Phylogenetics.Reconstructed.taggedPendantCDF yule (2 : Fin (3 + 2)))
      (2 * 3 * Real.exp (-(2 * 3 * t))) (Ici 0) t :=
  SPEC.2.2.2.2.2.2 yule rfl rfl 3 2 t ht

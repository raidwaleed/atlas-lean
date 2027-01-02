/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.LinePorosity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.Analysis.FractalUncertainty.SmoothCutoff
import MathlibExt.Analysis.FractalUncertainty.LogProfile
import MathlibExt.Analysis.FractalUncertainty.BalanceBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic weights for a set with holes on lines

At radius `2 ^ n`, use a relative smoothing radius `1 / (2 * n ^ (1/4))`. Dividing by
`n` keeps three derivatives bounded in normalized coordinates. Line porosity gives a
further negative power of `n` in the line moment, making those moments summable.
-/

open MeasureTheory Set Metric
open scoped ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth nonpositive weight on a shell of scale `R`, with scaled derivative bound
`D` through order three and constant inverse-square moment `-m` on unit directions. -/
public structure Shell (R D m : ℝ) (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ {x | ‖x‖ ∈ Icc (R / 2) (3 * R)}
  nonpos : ∀ x, f x ≤ 0
  moment : ∀ u, lineMoment f u = -m * ‖u‖
  bound : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ R * (R⁻¹ ^ i * D)

private lemma moment_rescale (f : E → ℝ) {R : ℝ} (hR : 0 < R) (u : E) :
    lineMoment (fun x ↦ R • f (R⁻¹ • x)) u = lineMoment f u := by
  calc
    _ = R * lineMoment f (R⁻¹ • u) := by
      unfold lineMoment
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [smul_comm R⁻¹ t u, smul_eq_mul, mul_div_assoc]
    _ = _ := by
      rw [lineMoment_smul f (inv_ne_zero hR.ne'), abs_of_pos (inv_pos.mpr hR),
        mul_inv_cancel_left₀ hR.ne']

private lemma moment_le_of_unit {f : E → ℝ} {m : ℝ} (hf : f 0 = 0)
    (h : ∀ θ : E, ‖θ‖ = 1 → |lineMoment f θ| ≤ m) (x : E) : lineMoment f x ≤ m * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, lineMoment, hf]
  have hx' := norm_pos_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx'.ne']
  have hle := (le_abs_self _).trans (h _ hunit)
  rw [lineMoment_smul f (inv_ne_zero hx'.ne'), abs_of_pos (inv_pos.mpr hx'),
    inv_mul_le_iff₀ hx', mul_comm ‖x‖] at hle
  exact hle

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma normalized_cutoffs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set E) (n : ℕ), 1 ≤ n →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ Icc 0 (1 / n : ℝ)) ∧
        (∀ x ∈ S, g x = 1 / n) ∧
        Function.support g ⊆ thickening (2 * (n : ℝ) ^ (1/4 : ℝ))⁻¹ S ∧
        ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_smooth_neighborhood_cutoff E
  let B := ∑ i ∈ Finset.range 4, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hC i
  refine ⟨8 * B, by positivity, ?_⟩
  intro S n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let a := 2 * (n : ℝ) ^ (1/4 : ℝ)
  have ha : 1 ≤ a := by
    unfold a
    linarith [Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have ha3 : a ^ 3 ≤ 8 * (n : ℝ) := by
    unfold a
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]
    have hpow := Real.rpow_le_self_of_one_le hn' (by norm_num : (1 / 4 : ℝ) * (3 : ℕ) ≤ 1)
    linarith
  obtain ⟨g, hg, hg0, hg1, hgs, hgd⟩ := h S a⁻¹ (by positivity)
  refine ⟨(n : ℝ)⁻¹ • g, hg.const_smul (n : ℝ)⁻¹, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Pi.smul_apply, smul_eq_mul, one_div]
    exact ⟨mul_nonneg (by positivity) (hg0 x).1,
      mul_le_of_le_one_right (by positivity) (hg0 x).2⟩
  · intro x hx
    rw [Pi.smul_apply, smul_eq_mul, hg1 x hx, mul_one, one_div]
  · intro x hx
    exact hgs (fun h0 ↦ hx (by rw [Pi.smul_apply, h0, smul_zero]))
  intro i hi x
  have hiB : C i ≤ B := Finset.single_le_sum (fun j _ ↦ hC j)
    (Finset.mem_range.mpr (by omega : i < 4))
  have hle := (pow_le_pow_right₀ ha hi).trans ha3
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), inv_mul_le_iff₀ hn0]
  refine (hgd i x).trans ?_
  rw [inv_pow, div_inv_eq_mul, show (n : ℝ) * (8 * B) = B * (8 * n) by ring]
  exact mul_le_mul hiB hle (pow_nonneg (by linarith) _) hB

private lemma normalized_shell (p K : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hK : 1 ≤ K) :
    ∃ C M α : ℝ, 0 ≤ C ∧ 0 < M ∧ 1 < α ∧ ∀ (H : ℝ) (Z : Set E),
      (∀ r ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = r →
        ∃ z ∈ segment ℝ a b, closedBall z (p * r) ∩ Z = ∅) →
      ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n ≤ K * H →
        ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
          tsupport g ⊆ {x | ‖x‖ ∈ Icc (1/2 : ℝ) 3} ∧
          (∀ x, (2 : ℝ) ^ n • x ∈ Z → ‖x‖ ∈ Icc (1 : ℝ) 2 → g x = 1 / n) ∧
          (∀ u, lineMoment g u ≤ M / (n : ℝ) ^ α * ‖u‖) ∧
          ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
  obtain ⟨C, hC, hcut⟩ := normalized_cutoffs (E := E)
  obtain ⟨δ, hδ, hpow⟩ := exists_lineMoment_power (E := E) hp hp' hK
  have hK0 : 0 < K := by linarith
  refine ⟨C, 32 * (2 * K / p) ^ δ, 1 + (1/4 : ℝ) * δ, hC, by positivity, by linarith, ?_⟩
  intro H Z hZ n hn hR
  let R := (2 : ℝ) ^ n
  let a := 2 * (n : ℝ) ^ (1/4 : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hR0 : 0 < R := by unfold R; positivity
  have ha : 2 ≤ a := by
    unfold a
    linarith [Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have ha0 : 0 < a := by linarith
  have haR : a ≤ R := by
    have h : 2 * (n : ℝ) ≤ R := by
      unfold R
      exact_mod_cast Nat.mul_le_pow (by decide : 2 ≠ 1) n
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hn' (by norm_num :
      (1 / 4 : ℝ) ≤ 1)) (by norm_num : (0 : ℝ) ≤ 2)).trans h
  let S := {x : E | R • x ∈ Z ∧ ‖x‖ ∈ Icc (1 : ℝ) 2}
  obtain ⟨g, hg, hg0, hg1, hgs, hgd⟩ := hcut S n hn
  have hnear (x : E) (hx : g x ≠ 0) :
      ‖x‖ ∈ Icc (1/2 : ℝ) 3 ∧ ∃ z ∈ Z, dist (R • x) z ≤ R / a := by
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (hgs hx)
    change dist x y < a⁻¹ at hxy
    have hhalf : a⁻¹ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) ha
    have hdist := abs_le.mp (abs_norm_sub_norm_le x y)
    rw [← dist_eq_norm] at hdist
    refine ⟨⟨by linarith [hy.2.1, hdist.1], by linarith [hy.2.2, hdist.2]⟩, R • y, hy.1, ?_⟩
    rw [dist_smul₀, Real.norm_of_nonneg hR0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hxy.le hR0.le
  refine ⟨g, hg, fun x ↦ (hg0 x).1, closure_minimal (fun x hx ↦ (hnear x hx).1)
    (isClosed_Icc.preimage continuous_norm), fun x hx hy ↦ hg1 x ⟨hx, hy⟩, ?_, hgd⟩
  apply moment_le_of_unit
  · by_contra hx
    have : (1/2 : ℝ) ≤ ‖(0 : E)‖ := (hnear 0 hx).1.1
    norm_num at this
  intro θ hθ
  let b := fun x : E ↦ R • g (R⁻¹ • x)
  have hb (x : E) : |b x| ≤ R / n := by
    rw [show b x = _ from smul_eq_mul R (g (R⁻¹ • x)), abs_mul, abs_of_pos hR0,
      abs_of_nonneg (hg0 _).1, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hg0 _).2 hR0.le
  have hb' (x : E) (hx : b x ≠ 0) :
      ‖x‖ ∈ Icc (R / 2) (3 * R) ∧ ∃ z ∈ Z, dist x z ≤ R / a := by
    obtain ⟨hh, hz⟩ := hnear (R⁻¹ • x) (fun h ↦ hx (by simp only [b, h, smul_zero]))
    rw [smul_inv_smul₀ hR0.ne'] at hz
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_eq_div] at hh
    exact ⟨⟨by linarith [(le_div_iff₀ hR0).mp hh.1], (div_le_iff₀ hR0).mp hh.2⟩, hz⟩
  have h := hpow H R (R / a) (R / n) Z hR0 hR ((one_le_div ha0).mpr haR)
    (by positivity) hZ b hb hb' θ hθ
  rw [← moment_rescale g hR0]
  refine h.trans_eq ?_
  have he : 4 * K / p * (R / a / R) = 2 * K / p / (n : ℝ) ^ (1/4 : ℝ) := by
    unfold a
    field_simp
    norm_num
  rw [he, Real.div_rpow (by positivity) (by positivity), Real.rpow_add hn0,
    Real.rpow_one, Real.rpow_mul hn0.le]
  field_simp

/-- Uniform dyadic weights. For `0 < p ≤ 1` and `K ≥ 1`, the constants `D`, `M` and
`α > 1` work for all scales `H` and sets `Z` with closed `p * r` holes centered on every
segment of length `1 < r < H`. At each `1 ≤ n` with `2 ^ n ≤ K * H`, the resulting shell
has line moment magnitude `M / n ^ α` on unit directions and is at most `-2 ^ n / n` on
points of `Z` of norm between `2 ^ n` and `2 * 2 ^ n`. -/
public theorem exists_dyadic_shells {p K : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hK : 1 ≤ K) :
    ∃ D M α : ℝ, 0 ≤ D ∧ 0 < M ∧ 1 < α ∧ ∀ (H : ℝ) (Z : Set E),
      (∀ r ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = r →
        ∃ z ∈ segment ℝ a b, closedBall z (p * r) ∩ Z = ∅) →
      ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n ≤ K * H →
        ∃ f : E → ℝ, Shell (2 ^ n) D (M / (n : ℝ) ^ α) f ∧
          ∀ x ∈ Z, ‖x‖ ∈ Icc ((2 : ℝ) ^ n) (2 * 2 ^ n) → f x ≤ -(2 ^ n / (n : ℝ)) := by
  obtain ⟨C, M, α, hC, hM, hα, h⟩ := normalized_shell (E := E) p K hp hp' hK
  obtain ⟨q, hq, hq0, hqs, hlog⟩ := exists_log_profile E
  obtain ⟨D, hD, hbound⟩ := exists_balance_bound hq hqs hC hM.le
  refine ⟨D, M, α, hD, hM, hα, ?_⟩
  intro H Z hZ n hn hR
  obtain ⟨g, hg, hg0, hgs, hg1, hgm, hgd⟩ := h H Z hZ n hn hR
  let R := (2 : ℝ) ^ n
  let m := M / (n : ℝ) ^ α
  let b := balance g q m
  have hR0 : 0 < R := by unfold R; positivity
  have hqsub : tsupport q ⊆ {x | ‖x‖ ∈ Icc (1 / 2 : ℝ) 3} := by
    intro x hx
    exact ⟨by linarith [(hqs hx).1], by linarith [(hqs hx).2]⟩
  have hb : ContDiff ℝ ∞ b := contDiff_balance (by norm_num) hg hq hgs hqsub m
  have hb0 (x : E) : b x ≤ -g x := balance_le_neg hq0 hgm x
  have hbs : tsupport b ⊆ {x | ‖x‖ ∈ Icc (1 / 2 : ℝ) 3} :=
    (tsupport_balance g q m).trans (union_subset hgs hqsub)
  have hm : |m| ≤ M := by
    unfold m
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self hM.le (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
  have hbd := hbound g hg hgs hgd m hm
  have hcomp : ContDiff ℝ ∞ (fun x ↦ b (R⁻¹ • x)) := hb.comp (contDiff_const.smul contDiff_id)
  refine ⟨fun x ↦ R • b (R⁻¹ • x), ⟨hcomp.const_smul R, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine closure_minimal ?_ (isClosed_Icc.preimage continuous_norm)
    intro x hx
    have hx' : b (R⁻¹ • x) ≠ 0 := fun h0 ↦ hx (by simp only [h0, smul_zero])
    have hmem : ‖R⁻¹ • x‖ ∈ Icc (1 / 2 : ℝ) 3 := hbs (subset_tsupport b hx')
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_eq_div] at hmem
    change ‖x‖ ∈ Icc (R / 2) (3 * R)
    exact ⟨by linarith [(le_div_iff₀ hR0).mp hmem.1], (div_le_iff₀ hR0).mp hmem.2⟩
  · intro x
    exact mul_nonpos_of_nonneg_of_nonpos hR0.le ((hb0 _).trans (neg_nonpos.mpr (hg0 _)))
  · intro u
    rw [moment_rescale b hR0]
    exact lineMoment_balance (by norm_num) hg.continuous hq.continuous hgs hqsub hlog m u
  · intro i hi x
    rw [iteratedFDeriv_const_smul_apply' (hcomp.contDiffAt.of_le (by simp)),
      iteratedFDeriv_comp_const_smul _ (hb.of_le (by simp)), norm_smul, norm_smul,
      Real.norm_of_nonneg hR0.le, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ i)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbd i hi _) (by positivity)) hR0.le
  · intro x hx hx'
    have hnrm : ‖R⁻¹ • x‖ ∈ Icc (1 : ℝ) 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_eq_div]
      exact ⟨(one_le_div hR0).mpr hx'.1, (div_le_iff₀ hR0).mpr hx'.2⟩
    have he := hg1 (R⁻¹ • x) (by change R • R⁻¹ • x ∈ Z; rwa [smul_inv_smul₀ hR0.ne']) hnrm
    have hh := mul_le_mul_of_nonneg_left (hb0 (R⁻¹ • x)) hR0.le
    rw [he, mul_neg, ← mul_div_assoc, mul_one] at hh
    exact hh

end FractalUncertainty

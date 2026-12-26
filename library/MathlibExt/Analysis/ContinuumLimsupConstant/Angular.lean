/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ContinuumLimsupConstant.MaximumBands
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Propagation through an angular interval

Map a vertical strip onto an ellipse by the hyperbolic cosine. Its left boundary covers the
last short interval of known small values. The three-lines estimate then enlarges that interval
by a fixed fraction of its length at the expense of a fixed loss in the exponent.
-/

open Set Filter Real Topology
open Complex (I)
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {A s c ν D B q : ℝ} {F : ℂ → ℂ}

private def arc (A s : ℝ) (z : ℂ) := ((A - s / 2 : ℝ) : ℂ) + (s / 2 : ℝ) * Complex.cosh z

private lemma arc_left (hs : 0 < s) (ha : s ≤ A) (z : ℂ) (hz : z.re = 0) :
    ∃ t ∈ Icc (0 : ℝ) A, arc A s z = t := by
  have he : z = (z.im : ℂ) * I := by
    have h := Complex.re_add_im z
    simpa [hz] using h.symm
  refine ⟨A - s / 2 + s / 2 * cos z.im, ?_, ?_⟩
  · constructor <;> nlinarith [neg_one_le_cos z.im, cos_le_one z.im]
  · unfold arc
    conv_lhs => rw [he, Complex.cosh_mul_I]
    push_cast
    rfl

private lemma arc_strip (hs : 0 < s) (hs' : s ≤ 1) (ha : s ≤ A) (ha' : A ≤ 2 * π)
    (z : ℂ) (hz : z.re ∈ Icc 0 (log 2)) : ‖arc A s z‖ ≤ 10 ∧ |(arc A s z).im| ≤ s := by
  have h₁ : ‖Complex.exp z‖ ≤ 2 := by
    rw [Complex.norm_exp, ← exp_log (by norm_num : (0 : ℝ) < 2), exp_le_exp]
    exact hz.2
  have h₂ : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, exp_le_one_iff]
    exact neg_nonpos.mpr hz.1
  have hh : ‖Complex.cosh z‖ ≤ 2 := by
    have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
    rw [← Complex.two_cosh, norm_mul] at h
    norm_num at h
    linarith
  have hd : ‖((s / 2 : ℝ) : ℂ) * Complex.cosh z‖ ≤ s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith
  constructor
  · unfold arc
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [pi_lt_four]
  · rw [arc, Complex.add_im, Complex.ofReal_im, zero_add]
    exact (Complex.abs_im_le_norm _).trans hd

private lemma arc_right (A s : ℝ) (hq : 0 < q) {t : ℝ}
    (ht : t ∈ Icc A (A + (cosh q - 1) / 2 * s)) :
    ∃ u ∈ Icc (0 : ℝ) q, arc A s u = t := by
  let f := fun x => A - s / 2 + s / 2 * cosh x
  have hh : t ∈ Icc (f 0) (f q) := by
    unfold f
    rw [cosh_zero]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hq.le (f := f) (by unfold f; fun_prop) hh
  refine ⟨u, hu, ?_⟩
  rw [← he]
  unfold arc f
  push_cast
  rfl

private lemma arc_step (hc : 0 < c) (hD : 0 < D) (hν : ν < 1) (hq : 0 < q)
    (hq' : q ≤ log 2) (hl : (D + c) * (q / log 2) ≤ c - ν * c)
    (hs : 0 < s) (hs' : s ≤ 1) (ha : s ≤ A) (ha' : A ≤ 2 * π) (hB : 0 < B)
    (hF : Differentiable ℂ F)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) A, ‖F t‖ ≤ exp (-c * B))
    (hbig : ∀ z : ℂ, ‖z‖ ≤ 10 → |z.im| ≤ s → ‖F z‖ ≤ exp (D * B)) :
    ∀ t ∈ Icc (0 : ℝ) (A + (cosh q - 1) / 2 * s), ‖F t‖ ≤ exp (-(ν * c) * B) := by
  intro t ht
  rcases le_or_gt t A with h | h
  · exact (hsmall t ⟨ht.1, h⟩).trans (exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (show ν * c ≤ c by nlinarith) hB.le]))
  obtain ⟨u, hu, he⟩ := arc_right A s hq ⟨h.le, ht.2⟩
  let G := F ∘ arc A s
  have hg : Differentiable ℂ G := hF.comp (by unfold arc Complex.cosh; fun_prop)
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have h₁ (z : ℂ) (hz : z.re ∈ Icc 0 (log 2)) : ‖G z‖ ≤ exp (D * B) := by
    obtain ⟨h₁, h₂⟩ := arc_strip hs hs' ha ha' z hz
    exact hbig _ h₁ h₂
  have h₂ (z : ℂ) (hz : z.re = 0) : ‖G z‖ ≤ exp (-c * B) := by
    obtain ⟨r, hr, hzr⟩ := arc_left hs ha z hz
    rw [show G z = F r by simp [G, hzr]]
    exact hsmall _ hr
  have h₃ (z : ℂ) (hz : z.re = log 2) := h₁ z ⟨hp.le.trans hz.ge, hz.le⟩
  have hle := strip_bound hg hp h₁ h₂ h₃ (z := (u : ℂ)) ⟨hu.1, hu.2.trans hq'⟩
  rw [show G u = F t by exact congrArg F he, Complex.ofReal_re, sub_zero, sub_zero] at hle
  have hm := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu.2 hp.le)
    (show 0 ≤ D + c by positivity)).trans hl
  exact hle.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hm hB.le]))

private lemma reset {l δ : ℝ} (hB : 0 < B) (h₁ : c * (ν * l) ≤ δ)
    (h₂ : log 2 ≤ c * (ν * l - 1) * B) {x y : ℂ}
    (hx : ‖x - y‖ ≤ exp (-δ * B)) (hy : ‖y‖ ≤ exp (-(ν * c) * (B * l))) :
    ‖x‖ ≤ exp (-c * B) := by
  have h : exp (-δ * B) ≤ exp (-(ν * c) * (B * l)) := by
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h₁ hB.le]
  have he : exp (log 2 + -(ν * c) * (B * l)) ≤ exp (-c * B) := by
    rw [exp_le_exp]
    linarith
  rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)] at he
  linarith [norm_le_norm_sub_add x y]

/-- Fix positive `c,D` and `ν < 1`. There exists `ρ > 0` with the following property. Let
positive widths `s i ≤ 1` and positive levels `B i` satisfy `B (i+1) = B i * l`,
`c (ν l) ≤ δ`, and `log 2 ≤ c (ν l - 1) B i`. For `0 ≤ i ≤ N` suppose the entire functions
`F i` have modulus at most `exp (D B i)` on `‖z‖ ≤ 10`, `|Im z| ≤ s i`, and at most
`exp (-c B i)` on `[0,s i]`. If consecutive functions differ by at most `exp (-δ B i)` on
`[0,2π]` and `ρ` times the sum of widths from `1` to `N` reaches `2π`, then
`‖F 0 (2π)‖ ≤ exp (-c B 0)`. -/
public theorem propagate (hc : 0 < c) (hD : 0 < D) (hν : ν < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N : ℕ) (s B : ℕ → ℝ) (l δ : ℝ) (F : ℕ → ℂ → ℂ),
      (∀ i, s i ∈ Ioc (0 : ℝ) 1) → (∀ i, 0 < B i) → (∀ i, B (i + 1) = B i * l) →
      c * (ν * l) ≤ δ → (∀ i, log 2 ≤ c * (ν * l - 1) * B i) →
      (∀ i ≤ N, Differentiable ℂ (F i)) →
      (∀ i ≤ N, ∀ z : ℂ, ‖z‖ ≤ 10 → |z.im| ≤ s i → ‖F i z‖ ≤ exp (D * B i)) →
      (∀ i ≤ N, ∀ t ∈ Icc (0 : ℝ) (s i), ‖F i t‖ ≤ exp (-c * B i)) →
      (∀ i < N, ∀ t ∈ Icc (0 : ℝ) (2 * π), ‖F i t - F (i + 1) t‖ ≤ exp (-δ * B i)) →
      2 * π ≤ ρ * (∑ i ∈ Finset.Ico 1 (N + 1), s i) →
      ‖F 0 (2 * π)‖ ≤ exp (-c * B 0) := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨q, hq, hq'⟩ := exists_between (show 0 < min (log 2) ((c - ν * c) * log 2 / (D + c)) by
    have : 0 < c - ν * c := by nlinarith
    positivity)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hq'
  have hl : (D + c) * (q / log 2) ≤ c - ν * c := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith [(lt_div_iff₀ (by positivity)).mp h₂]
  let ρ := (cosh q - 1) / 2
  have hρ : 0 < ρ := by
    have h := one_lt_exp_iff.mpr hq
    have h' := sq_pos_of_pos (sub_pos.mpr h)
    unfold ρ
    rw [cosh_eq, exp_neg]
    apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    field_simp
    linarith
  refine ⟨ρ, hρ, ?_⟩
  intro N s B l δ F hs hB hnext hδ hreset hF hbig hsmall hdiff hsum
  let R := fun i => ρ * (∑ j ∈ Finset.Ico (i + 1) (N + 1), s j)
  let A := fun i => max (s i) (min (2 * π) (R i))
  have ha (i) : A i ≤ 2 * π := max_le ((hs i).2.trans (by linarith [Real.pi_gt_three]))
    (min_le_left _ _)
  have h (i : ℕ) (hi : i ≤ N) : ∀ t ∈ Icc (0 : ℝ) (A i), ‖F i t‖ ≤ exp (-c * B i) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have he : A N = s N := by
        apply max_eq_left
        exact (min_le_right _ _).trans (by simpa [R] using (hs N).1.le)
      rw [he]
      exact hsmall N le_rfl
    | of_succ i hi ih =>
      intro t ht
      rcases le_max_iff.mp ht.2 with hts | ht'
      · exact hsmall i hi.le t ⟨ht.1, hts⟩
      have he : R i = ρ * s (i + 1) + R (i + 1) := by
        unfold R
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), mul_add]
      have hu : t ≤ A (i + 1) + ρ * s (i + 1) := by
        rw [le_min_iff, he] at ht'
        have hle : t - ρ * s (i + 1) ≤ min (2 * π) (R (i + 1)) :=
          le_min (by nlinarith [ht'.1, (hs (i + 1)).1]) (by linarith [ht'.2])
        exact sub_le_iff_le_add.mp (hle.trans (le_max_right _ _))
      refine reset (hB i) hδ (hreset i) (hdiff i hi t ⟨ht.1, ht.2.trans (ha i)⟩) ?_
      rw [← hnext]
      exact arc_step hc hD hν hq h₁.le hl (hs _).1 (hs _).2 (le_max_left _ _) (ha _)
        (hB _) (hF _ hi) ih (hbig _ hi) t ⟨ht.1, hu⟩
  have hle : 2 * π ≤ A 0 := (le_min le_rfl hsum).trans (le_max_right _ _)
  simpa using h 0 (Nat.zero_le N) (2 * π) ⟨by positivity, hle⟩

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

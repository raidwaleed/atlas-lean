/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A power saving from holes in intervals

Split at a missing interval and pad both children to a fixed minimum fraction of the
parent length. The loss in total length pays for the negative power of each child length.
-/

open Set MeasureTheory Filter Topology

namespace FractalUncertainty

variable {p δ T L : ℝ} {S : Set ℝ}

private lemma split_lengths {l z : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 4) (hl : 0 < l)
    (hz : z ∈ Icc 0 l) :
    let u := max (z - p * l) (p * l / 2)
    let v := max (l - z - p * l) (p * l / 2)
    u + v ≤ (1 - p / 2) * l ∧ u ≤ (1 - p) * l ∧ v ≤ (1 - p) * l := by
  have hpl := mul_le_mul_of_nonneg_right hp' hl.le
  have hpos := mul_pos hp hl
  dsimp
  constructor
  · simp only [max_def]
    split_ifs <;> linarith [hz.1, hz.2]
  · exact ⟨max_le (by linarith [hz.2]) (by linarith),
      max_le (by linarith [hz.1]) (by linarith)⟩

private lemma child_cost (hp : 0 < p) (hT : 0 < T) (hδ : 0 < δ)
    {x l : ℝ} (hl : 0 < l) (hx : p * l / 2 ≤ x) :
    x * (T / x) ^ δ ≤ x * ((2 / p) ^ δ * (T / l) ^ δ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hδ.le) hx0.le
  calc
    T / x ≤ T / (p * l / 2) := div_le_div_of_nonneg_left hT.le (by positivity) hx
    _ = _ := by field_simp

private lemma length_bound_aux (hp : 0 < p) (hp' : p ≤ 1 / 4) (hT : 0 < T)
    (hδ : 0 < δ) (hc : (1 - p / 2) * (2 / p) ^ δ ≤ 1)
    (holes : ∀ x l : ℝ, T < l → l ≤ L → ∃ z ∈ Icc 0 l,
      ∀ y ∈ S, p * l ≤ |y - (x + z)|)
    (k : ℕ) (x l : ℝ) (hl : 0 < l) (hl' : l ≤ L) (hk : (1 - p) ^ k * l ≤ T) :
    volume.real (S ∩ Icc x (x + l)) ≤ l * (T / l) ^ δ := by
  have short (x l : ℝ) (hl : 0 < l) (h : l ≤ T) :
      volume.real (S ∩ Icc x (x + l)) ≤ l * (T / l) ^ δ := by
    refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hl.le), add_sub_cancel_left]
    exact le_mul_of_one_le_right hl.le (Real.one_le_rpow ((one_le_div hl).mpr h) hδ.le)
  induction k generalizing l x with
  | zero => exact short x l hl (by simpa using hk)
  | succ k ih =>
    by_cases h : l ≤ T
    · exact short x l hl h
    obtain ⟨z, hz, hz'⟩ := holes x l (lt_of_not_ge h) hl'
    let u := max (z - p * l) (p * l / 2)
    let v := max (l - z - p * l) (p * l / 2)
    have hu : p * l / 2 ≤ u := le_max_right ..
    have hv : p * l / 2 ≤ v := le_max_right ..
    obtain ⟨hs, hu', hv'⟩ := split_lengths hp hp' hl hz
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
    have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
    let y := x + l - v
    have hsub : S ∩ Icc x (x + l) ⊆ (S ∩ Icc x (x + u)) ∪ (S ∩ Icc y (y + v)) := by
      rintro t ⟨ht, ht1, ht2⟩
      rcases le_abs.mp (hz' t ht) with hright | hleft
      · right
        have hvx : l - z - p * l ≤ v := le_max_left ..
        exact ⟨ht, by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      · left
        have hux : z - p * l ≤ u := le_max_left ..
        exact ⟨ht, ht1, by linarith⟩
    have hscale : (1 - p) * l ≤ L := by nlinarith
    have hstep (w : ℝ) (hw : w ≤ (1 - p) * l) : (1 - p) ^ k * w ≤ T := by
      rw [pow_succ, mul_assoc] at hk
      exact le_trans (mul_le_mul_of_nonneg_left hw (pow_nonneg (by linarith) _)) hk
    refine (measureReal_mono hsub (measure_union_ne_top
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne))).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (ih x u hu0 (hu'.trans hscale) (hstep u hu'))
      (ih y v hv0 (hv'.trans hscale) (hstep v hv'))).trans ?_
    refine (add_le_add (child_cost hp hT hδ hl hu) (child_cost hp hT hδ hl hv)).trans ?_
    rw [← add_mul]
    calc
      _ ≤ (1 - p / 2) * l * ((2 / p) ^ δ * (T / l) ^ δ) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (1 - p / 2) * (2 / p) ^ δ * (l * (T / l) ^ δ) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hc

/-- If `0 < p ≤ 1/4`, there is a positive exponent independent of both scales with the
following property. For `T > 0`, suppose every interval of length `l` with `T < l ≤ L` has a point
at distance at least `p * l` from every point of `S`. In every interval of positive
length `l ≤ L` the length of `S` is at most `l * (T / l) ^ δ`. -/
public theorem exists_length_power_of_gaps (hp : 0 < p) (hp' : p ≤ 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T L : ℝ) (S : Set ℝ), 0 < T →
      (∀ x l : ℝ, T < l → l ≤ L → ∃ z ∈ Icc 0 l, ∀ y ∈ S, p * l ≤ |y - (x + z)|) →
      ∀ x l : ℝ, 0 < l → l ≤ L → volume.real (S ∩ Icc x (x + l)) ≤ l * (T / l) ^ δ := by
  have hc : Continuous (fun z : ℝ ↦ (1 - p / 2) * (2 / p) ^ z) :=
    continuous_const.mul (Real.continuous_const_rpow (by positivity))
  have ht : ∀ᶠ z : ℝ in 𝓝 0, (1 - p / 2) * (2 / p) ^ z < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp; linarith)
  obtain ⟨δ, hδ, hsmall⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually ht).exists
  refine ⟨δ, hδ, ?_⟩
  intro T L S hT holes x l hl hl'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hT hl) (sub_lt_self 1 hp)
  exact length_bound_aux hp hp' hT hδ hsmall.le holes k x l hl hl'
    ((lt_div_iff₀ hl).mp hk).le

end FractalUncertainty

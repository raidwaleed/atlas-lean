/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Slope

/-!
# Jensen's inequality for convex functions on `(0, b]`

Let `f` be convex on the half-open interval `(0, b]` and let `R` take values in `(0, b]` on
`(0, T)`, `T ≥ 0`. Then the time average satisfies Jensen's inequality

  `T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t)`,

provided `R` and `f ∘ R` are interval integrable on `[0, T]`. No monotonicity of `f` is needed;
the convex antitone case (the setting of the source, and of the declaration name) is a special
case.

Mathlib's `ConvexOn.map_set_average_le` asks for a closed domain on which `f` is continuous.
The domain `(0, b]` is not closed, and `f` may be unbounded near `0` (for instance
`f x = 1 / x`), so that lemma does not apply directly. The proof here uses a supporting line
at the average `m`: when `m < b`, the left secant slopes at `m` are bounded by the right secant
slope to `b`, so their supremum exists; when `m = b`, `R = b` almost everywhere on `(0, T)`.

## Main results

* `mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc`: Jensen's inequality for the time
  average, for `T ≥ 0`, `f` convex on `(0, b]`, `R` with values in `(0, b]` on `(0, T)`, and
  `R`, `f ∘ R` interval integrable on `[0, T]`.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace MetaMathlibExt.ConvexAntitone

/-- A convex function on `(0, b]` has a supporting line at every `m ∈ (0, b)`. (Antitonicity is
not needed: the left secant slopes at `m` are bounded by the right secant slope to `b`.) -/
private theorem exists_add_mul_sub_le_of_convexOn_antitoneOn_Ioc {f : ℝ → ℝ} {b m : ℝ}
    (hf : ConvexOn ℝ (Ioc 0 b) f) (hm : m ∈ Ioo 0 b) :
    ∃ s, ∀ y ∈ Ioc 0 b, f m + s * (y - m) ≤ f y := by
  set S : Set ℝ := (fun x => (f m - f x) / (m - x)) '' Ioo 0 m with hS
  have hne : S.Nonempty := ⟨_, mem_image_of_mem _ (⟨half_pos hm.1, half_lt_self hm.1⟩ :
    m / 2 ∈ Ioo 0 m)⟩
  have hbmem : b ∈ Ioc 0 b := ⟨hm.1.trans hm.2, le_rfl⟩
  have hbdd : ∀ z ∈ S, z ≤ (f b - f m) / (b - m) := by
    rintro z ⟨x, hx, rfl⟩
    exact hf.slope_mono_adjacent ⟨hx.1, hx.2.le.trans hm.2.le⟩ hbmem hx.2 hm.2
  refine ⟨sSup S, fun y hy => ?_⟩
  rcases lt_trichotomy y m with hym | rfl | hmy
  · have hmem : (f m - f y) / (m - y) ∈ S := mem_image_of_mem _ ⟨hy.1, hym⟩
    have hle : (f m - f y) / (m - y) ≤ sSup S := le_csSup ⟨_, hbdd⟩ hmem
    have hpos : 0 < m - y := by linarith
    rw [div_le_iff₀ hpos] at hle
    nlinarith
  · simp
  · have hle : sSup S ≤ (f y - f m) / (y - m) := by
      refine csSup_le hne ?_
      rintro z ⟨x, hx, rfl⟩
      exact hf.slope_mono_adjacent ⟨hx.1, hx.2.le.trans hm.2.le⟩ hy hx.2 hmy
    have hpos : 0 < y - m := by linarith
    rw [le_div_iff₀ hpos] at hle
    linarith

/-- **Jensen's inequality for a convex function of a path in `(0, b]`.** Let `f` be convex on
`(0, b]`, let `T ≥ 0`, and let `R t ∈ (0, b]` for every `t ∈ (0, T)`. If `R` and `f ∘ R` are
interval integrable on `[0, T]`, then
`T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t)`.

`f` need not be antitone (despite the name), `T = 0` is allowed (both sides vanish), and `R` is
constrained only on the open interval `(0, T)`. The source's statement, for `f` convex and
antitone, `T > 0` and `R t ∈ (0, b]` on `[0, T]`, is a special case.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, proof of
Proposition 1 (Jensen's inequality for the time average of a convex function of the effective
reproduction number). -/
theorem mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc {f R : ℝ → ℝ} {b T : ℝ}
    (hT : 0 ≤ T) (hf : ConvexOn ℝ (Ioc 0 b) f)
    (hR : ∀ t ∈ Ioo 0 T, R t ∈ Ioc 0 b) (hRi : IntervalIntegrable R volume 0 T)
    (hfi : IntervalIntegrable (fun t => f (R t)) volume 0 T) :
    T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t) := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  set m := (∫ t in 0..T, R t) / T with hmdef
  have hpos : 0 < ∫ t in 0..T, R t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hRi (fun t ht => (hR t ht).1) hT
  have hleb : ∫ t in 0..T, R t ≤ T * b := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hT.le hRi intervalIntegrable_const
      (fun t ht => (hR t ht).2)
    simpa [mul_comm] using this
  have hm : m ∈ Ioc 0 b := by
    refine ⟨div_pos hpos hT, ?_⟩
    rw [hmdef, div_le_iff₀ hT]
    linarith
  have hIm : ∫ t in 0..T, R t = T * m := by
    rw [hmdef]; field_simp
  rcases hm.2.lt_or_eq with hmb | hmb
  · obtain ⟨s, hs⟩ := exists_add_mul_sub_le_of_convexOn_antitoneOn_Ioc hf ⟨hm.1, hmb⟩
    have hlin : IntervalIntegrable (fun t => f m + s * (R t - m)) volume 0 T :=
      intervalIntegrable_const.add ((hRi.sub intervalIntegrable_const).const_mul s)
    have hmono : ∫ t in 0..T, (f m + s * (R t - m)) ≤ ∫ t in 0..T, f (R t) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hT.le hlin hfi
        fun t ht => hs (R t) (hR t ht)
    have heval : ∫ t in 0..T, (f m + s * (R t - m)) = T * f m := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hRi.sub intervalIntegrable_const).const_mul s), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hRi intervalIntegrable_const, hIm]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    linarith
  · -- `m = b`: then `R = b` almost everywhere on `(0, T)`.
    have hT0 : Ioc T 0 = ∅ := Ioc_eq_empty (not_lt.2 hT.le)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T ∪ Ioc T 0)] (fun t => b - R t) := by
      rw [hT0, union_empty, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact sub_nonneg.2 (hR t ht).2
    have hint : ∫ t in 0..T, (b - R t) = 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hRi, hIm, hmb]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn
      (intervalIntegrable_const.sub hRi)).1 hint
    rw [hT0, union_empty] at hae
    have hcongr : ∫ t in 0..T, f (R t) = ∫ t in 0..T, f b := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hT.le]
      filter_upwards [hae] with t ht
      have : R t = b := by simp only [Pi.zero_apply] at ht; linarith
      rw [this]
    rw [hcongr, hmb]
    simp

end MetaMathlibExt.ConvexAntitone

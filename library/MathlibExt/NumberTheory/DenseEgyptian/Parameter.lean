/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing scale in a logarithmic correction

At a scale `x = t (c + d log(log t) / log t)`, with `c > 0`, replacing
`c t log(log t) / log t` by `x log(log x) / log x` makes an error of order
o(`x / log x`).
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Asymptotics

local notation "L" => (fun t : ℝ ↦ log (log t) / log t)

private theorem tendsto_correction : Tendsto L atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop

private theorem tendsto_squared_log :
    Tendsto (fun t : ℝ ↦ (log (log t)) ^ 2 / log t) atTop (𝓝 0) :=
  (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_log_atTop

private theorem scaled_error_identity {t c d : ℝ} (ht : 1 < t)
    (hq : 0 < c + d * L t) (hx : 1 < t * (c + d * L t)) :
    let q := c + d * L t
    let x := t * q
    (c * t * L t - x * L x) / (x / log x) =
      -d / q * (log (log t) ^ 2 / log t) + c / q * log q * L t -
        log (1 + log q / log t) := by
  dsimp only
  set q := c + d * L t with heq
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hlog : log (t * q) = log t + log q := log_mul ht₀.ne' hq.ne'
  have htlog := log_pos ht
  have hxlog := log_pos hx
  have hratio : 0 < 1 + log q / log t := by
    have hr : 1 + log q / log t = (log t + log q) / log t := by field_simp
    rw [hr, ← hlog]
    exact div_pos hxlog htlog
  have hloglog : log (log (t * q)) = log (log t) + log (1 + log q / log t) := by
    rw [← log_mul htlog.ne' hratio.ne', hlog]
    congr 1
    field_simp
  rw [hloglog]
  field_simp [ht₀.ne', hq.ne', htlog.ne', hxlog.ne']
  rw [hlog]
  rw [heq]
  dsimp only
  field_simp [htlog.ne']
  ring

/-- For `c > 0`, write `L(t) = log(log t) / log t` and `x(t) = t (c + d L(t))`.
Then `c t L(t) − x(t) L(x(t))` is little-o of `x(t) / log(x(t))` at infinity. -/
public theorem correction_at_scaled_argument (c d : ℝ) (hc : 0 < c) :
    let x := fun t : ℝ ↦ t * (c + d * L t)
    (fun t ↦ c * t * L t - x t * L (x t)) =o[atTop] (fun t ↦ x t / log (x t)) := by
  let q := fun t : ℝ ↦ c + d * L t
  let x := fun t : ℝ ↦ t * q t
  have hq : Tendsto q atTop (𝓝 c) := by
    simpa [q] using tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_correction)
  have hx : Tendsto x atTop atTop := Tendsto.atTop_mul_pos hc tendsto_id hq
  have hlog := hq.log hc.ne'
  have ht₁ : Tendsto (fun t ↦ -d / q t * (log (log t) ^ 2 / log t)) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, mul_zero] using
      ((tendsto_const_nhds.div hq hc.ne').mul tendsto_squared_log)
  have ht₂ : Tendsto (fun t ↦ c / q t * log (q t) * L t) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, mul_zero] using
      (((tendsto_const_nhds.div hq hc.ne').mul hlog).mul tendsto_correction)
  have ht₃ : Tendsto (fun t ↦ log (1 + log (q t) / log t)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.div_atTop tendsto_log_atTop)).log
      (by norm_num)
  have eventually_pos := hx.eventually_gt_atTop 1
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_pos] with t ht
    exact fun hg ↦ False.elim ((div_pos (zero_lt_one.trans ht) (log_pos ht)).ne' hg)
  · apply Tendsto.congr' _ (by simpa only [add_zero, sub_zero] using (ht₁.add ht₂).sub ht₃)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_const_lt hc, eventually_pos]
      with t ht hp hx₁
    exact (scaled_error_identity (c := c) (d := d) ht hp hx₁).symm

local notation "a₀" => exp (-1)
local notation "b₀" => (1 - a₀)

private theorem main_density_pos : 0 < b₀ := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

/-- The real cutoff for a unit reciprocal sum and `t` terms, including the first
`log(log t) / log t` correction.

Source: [G. Martin, *Denser Egyptian fractions* (p. 236, (9) with `r = 1`)][martin2000denser]. -/
@[expose] public noncomputable def denominatorScale (t : ℝ) : ℝ :=
  t * (1 / b₀ + (22 - 25 * a₀) / b₀ ^ 2 * L t)

/-- The ratio of the corrected cutoff to `t` tends to `1 / (1 − exp(−1))` as `t → ∞`. -/
public theorem tendsto_denominatorScale_div :
    Tendsto (fun t ↦ denominatorScale t / t) atTop (𝓝 (1 / b₀)) := by
  have h : Tendsto (fun t ↦ 1 / b₀ + (22 - 25 * a₀) / b₀ ^ 2 * L t) atTop (𝓝 (1 / b₀)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_correction)
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  simp [denominatorScale, ht]

/-- The corrected cutoff tends to infinity with `t`. -/
public theorem tendsto_denominatorScale_atTop : Tendsto denominatorScale atTop atTop := by
  apply (Tendsto.atTop_mul_pos (one_div_pos.mpr main_density_pos) tendsto_id
    tendsto_denominatorScale_div).congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  change t * (denominatorScale t / t) = denominatorScale t
  field_simp

/-- With `x` the corrected cutoff and `b = 1 − exp(−1)`, subtracting the main
cardinality term `b x − 22 b x log(log x) / log x` from `t` leaves
`3 exp(−1) x log(log x) / log x`, up to little-o of `x / log x`.

Source: [G. Martin, *Denser Egyptian fractions* (p. 236, equation (9))][martin2000denser]. -/
public theorem denominatorScale_card_error :
    (fun t ↦ t - (b₀ * denominatorScale t - 22 * b₀ * denominatorScale t * L (denominatorScale t)) -
      3 * a₀ * denominatorScale t * L (denominatorScale t)) =o[atTop]
      (fun t ↦ denominatorScale t / log (denominatorScale t)) := by
  have H := correction_at_scaled_argument (1 / b₀) ((22 - 25 * a₀) / b₀ ^ 2)
    (one_div_pos.mpr main_density_pos)
  apply (H.const_mul_left (-(22 - 25 * a₀))).congr_left
  intro t
  change -(22 - 25 * a₀) * (1 / b₀ * t * L t - denominatorScale t * L (denominatorScale t)) = _
  generalize L (denominatorScale t) = v
  unfold denominatorScale
  generalize L t = u
  have hb := main_density_pos.ne'
  field_simp [hb]
  ring

end MathlibExt.NumberTheory.DenseEgyptian

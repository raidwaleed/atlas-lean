/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.DualDiff
public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Monomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The dual sums of the differenced logarithmic phase

For `K, h > 0` and natural `M', B', r` with `M' ≥ 1`, `B' ≤ 2M'`, `1 ≤ r`, `200 r ≤ M'`,
`h² ≤ K/(300 M')` and `M' ≤ X = √(K/M')`, put `ρ = r X`. The differenced dual sums of
`norm_sum_dual_diff_raw` over `M' ≤ u < B' - r` are `O(ρ^{2/7} M'^{2/7} + ρ^{13/28} M'^{-1/28} +
ρ^{1/2} M'^{-1/3} + ρ^{-1/2} M' + log (2 + ρ) + 1 + ρ^{2/5})` (`norm_sum_dual_diff_le`).
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex Set
open scoped Real

/- `F'(b) - F'(a)` for the differenced dual phase, by the mean value theorem. -/
private lemma Lambda_le {K h a b r : ℝ} (hK : 0 < K) (hh : 0 < h) (hr : 0 < r) (ha : 0 < a)
    (hab : a < b) (hra : 100 * r ≤ a) (hρ : h ^ 2 ≤ 1 / 100 * (K / (b + r))) :
    0 ≤ dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) ∧
      dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) ≤
        (b - a) * (21 / 20 * (r * (3 * Real.sqrt (K / a) ^ 5 / (4 * K ^ 2)))) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun u => dX K h (u + r) - dX K h u)
      (dR1 K h (dX K h (x + r)) - dR1 K h (dX K h x)) x := fun x hx =>
    ((hasDerivAt_dX hK hh.le (by linarith)).comp_add_const x r).sub (hasDerivAt_dX hK hh.le hx)
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun u => dX K h (u + r) - dX K h u)
    (fun x => dR1 K h (dX K h (x + r)) - dR1 K h (dX K h x)) hab
    (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hd x (by linarith [hx.1]))
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  have hdb := (diff_bounds hK hh.le hξ0 hr (by linarith [hξ.1]) (hρ.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK.le (by linarith) (by linarith [hξ.2]))
      (by norm_num)))).1
  rw [eq_div_iff (by linarith)] at e
  have hsq : Real.sqrt (K / ξ) ^ 5 ≤ Real.sqrt (K / a) ^ 5 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hK.le ha
      hξ.1.le)) 5
  have h0 : 0 ≤ 9 / 10 * (r * (3 * Real.sqrt (K / ξ) ^ 5 / (4 * K ^ 2))) := by positivity
  have hba : 0 < b - a := by linarith
  constructor
  · have : dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) =
        (dR1 K h (dX K h (ξ + r)) - dR1 K h (dX K h ξ)) * (b - a) := by rw [← e]
    rw [this]; exact mul_nonneg (by linarith [hdb.1]) hba.le
  · have : dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) =
        (dR1 K h (dX K h (ξ + r)) - dR1 K h (dX K h ξ)) * (b - a) := by rw [← e]
    rw [this, mul_comm]
    refine mul_le_mul_of_nonneg_left (hdb.2.trans ?_) hba.le
    gcongr

private lemma mono_eq_mul (ρ m c p q : ℝ) : mono ρ m c p q = c * mono ρ m 1 p q := by
  unfold mono; ring

private lemma mono_exp_le {ρ m c p p' q : ℝ} (hρ : 1 ≤ ρ) (hm : 0 < m) (hc : 0 ≤ c) (hp : p ≤ p') :
    mono ρ m c p q ≤ mono ρ m c p' q := by
  unfold mono
  have := Real.rpow_le_rpow_of_exponent_le hρ hp
  have : 0 ≤ m ^ q := by positivity
  gcongr

private lemma mono_congr {ρ m c p q c' p' q' : ℝ} (hc : c = c') (hp : p = p') (hq : q = q') :
    mono ρ m c p q = mono ρ m c' p' q' := by rw [hc, hp, hq]

/- The final combination in `raw_to_mono`. -/
private lemma combine_mono {ρ m c₁ c₂ c₃ c₄ c₅ c₆ L1 I1 I2 I3 T5 T6 T7 lg : ℝ} (hρ : 0 < ρ) (hm : 0
    < m)
    (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂) (hc₃0 : 0 < c₃) (hc₄0 : 0 < c₄) (hc₅0 : 0 < c₅) (hc₆0 : 0 < c₆)
    (hL1 : 0 ≤ L1) (hlg : 0 ≤ lg) (f1 : L1 ≤ mono ρ m c₁ (-(1 / 2)) 1)
    (f2 : I1 ≤ mono ρ m c₂ (11 / 14) (-(5 / 7))) (f3 : I2 ≤ mono ρ m c₃ (27 / 28) (-(29 / 28)))
    (f4 : I3 ≤ mono ρ m c₄ 1 (-(4 / 3))) (f5 : T5 ≤ mono ρ m c₅ (-(1 / 2)) 1)
    (f6 : T6 ≤ 21 + lg) (f7 : T7 ≤ mono ρ m c₆ (2 / 5) 0) (h0 : 0 ≤ I1 + I2 + I3 + 1) :
    L1 * (I1 + I2 + I3 + 1) + T5 + T6 + T7 ≤
    (c₁ * c₂ + c₁ * c₃ + c₁ * c₄ + c₁ + c₅ + 21 + c₆) * (mono ρ m 1 (2 / 7) (2 / 7) +
      mono ρ m 1 (13 / 28) (-(1 / 28)) + mono ρ m 1 (1 / 2) (-(1 / 3)) + mono ρ m 1 (-(1 / 2)) 1 +
      lg + 1 + mono ρ m 1 (2 / 5) 0) := by
  have hM : ∀ p q : ℝ, 0 ≤ mono ρ m 1 p q := fun p q => (mono_pos hρ hm one_pos).le
  have hm1' : 0 ≤ mono ρ m c₁ (-(1 / 2)) 1 := (mono_pos hρ hm hc₁0).le
  have e1 : mono ρ m c₁ (-(1 / 2)) 1 * mono ρ m c₂ (11 / 14) (-(5 / 7)) =
      c₁ * c₂ * mono ρ m 1 (2 / 7) (2 / 7) := by
    rw [mono_mul hρ hm]; unfold mono; ring_nf
  have e2 : mono ρ m c₁ (-(1 / 2)) 1 * mono ρ m c₃ (27 / 28) (-(29 / 28)) =
      c₁ * c₃ * mono ρ m 1 (13 / 28) (-(1 / 28)) := by
    rw [mono_mul hρ hm]; unfold mono; ring_nf
  have e3 : mono ρ m c₁ (-(1 / 2)) 1 * mono ρ m c₄ 1 (-(4 / 3)) =
      c₁ * c₄ * mono ρ m 1 (1 / 2) (-(1 / 3)) := by
    rw [mono_mul hρ hm]; unfold mono; ring_nf
  have e4 : mono ρ m c₁ (-(1 / 2)) 1 = c₁ * mono ρ m 1 (-(1 / 2)) 1 := mono_eq_mul _ _ _ _ _
  have e5 : mono ρ m c₅ (-(1 / 2)) 1 = c₅ * mono ρ m 1 (-(1 / 2)) 1 := mono_eq_mul _ _ _ _ _
  have e6 : mono ρ m c₆ (2 / 5) 0 = c₆ * mono ρ m 1 (2 / 5) 0 := mono_eq_mul _ _ _ _ _
  have hinner : I1 + I2 + I3 + 1 ≤
      mono ρ m c₂ (11 / 14) (-(5 / 7)) + mono ρ m c₃ (27 / 28) (-(29 / 28)) +
        mono ρ m c₄ 1 (-(4 / 3)) + 1 := by linarith
  have step1 : L1 * (I1 + I2 + I3 + 1) ≤ c₁ * c₂ * mono ρ m 1 (2 / 7) (2 / 7) +
      c₁ * c₃ * mono ρ m 1 (13 / 28) (-(1 / 28)) + c₁ * c₄ * mono ρ m 1 (1 / 2) (-(1 / 3)) +
      c₁ * mono ρ m 1 (-(1 / 2)) 1 := by
    calc _ ≤ mono ρ m c₁ (-(1 / 2)) 1 * (I1 + I2 + I3 + 1) := mul_le_mul_of_nonneg_right f1 h0
      _ ≤ mono ρ m c₁ (-(1 / 2)) 1 * (mono ρ m c₂ (11 / 14) (-(5 / 7)) +
          mono ρ m c₃ (27 / 28) (-(29 / 28)) + mono ρ m c₄ 1 (-(4 / 3)) + 1) :=
          mul_le_mul_of_nonneg_left hinner hm1'
      _ = _ := by rw [mul_add, mul_add, mul_add, e1, e2, e3, mul_one, e4]
  set C₀ := c₁ * c₂ + c₁ * c₃ + c₁ * c₄ + c₁ + c₅ + 21 + c₆ with hC₀
  have p12 : 0 ≤ c₁ * c₂ := by positivity
  have p13 : 0 ≤ c₁ * c₃ := by positivity
  have p14 : 0 ≤ c₁ * c₄ := by positivity
  have hC : ∀ c : ℝ, c ≤ C₀ → ∀ t, 0 ≤ t → c * t ≤ C₀ * t :=
    fun c hc t ht => mul_le_mul_of_nonneg_right hc ht
  have k1 := hC (c₁ * c₂) (by linarith) _ (hM (2 / 7) (2 / 7))
  have k2 := hC (c₁ * c₃) (by linarith) _ (hM (13 / 28) (-(1 / 28)))
  have k3 := hC (c₁ * c₄) (by linarith) _ (hM (1 / 2) (-(1 / 3)))
  have k4 := hC (c₁ + c₅) (by linarith) _ (hM (-(1 / 2)) 1)
  have k5 := hC 1 (by linarith) _ hlg
  have k6 := hC 21 (by linarith) 1 zero_le_one
  have k7 := hC c₆ (by linarith) _ (hM (2 / 5) 0)
  rw [e5] at f5
  rw [e6] at f7
  have hexp : C₀ * (mono ρ m 1 (2 / 7) (2 / 7) + mono ρ m 1 (13 / 28) (-(1 / 28)) +
      mono ρ m 1 (1 / 2) (-(1 / 3)) + mono ρ m 1 (-(1 / 2)) 1 + lg + 1 + mono ρ m 1 (2 / 5) 0) =
      C₀ * mono ρ m 1 (2 / 7) (2 / 7) + C₀ * mono ρ m 1 (13 / 28) (-(1 / 28)) +
      C₀ * mono ρ m 1 (1 / 2) (-(1 / 3)) + C₀ * mono ρ m 1 (-(1 / 2)) 1 + C₀ * lg + C₀ * 1 +
      C₀ * mono ρ m 1 (2 / 5) 0 := by ring
  have hk4 : (c₁ + c₅) * mono ρ m 1 (-(1 / 2)) 1 = c₁ * mono ρ m 1 (-(1 / 2)) 1 +
      c₅ * mono ρ m 1 (-(1 / 2)) 1 := by ring
  rw [hexp]
  linarith

/- The raw bound of `norm_sum_dual_diff_raw` in monomial form. -/
private lemma raw_to_mono : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ρ m l₂ l₃ l Λ w : ℝ}, 1 ≤ ρ → 0 < m → 1 ≤ m →
    mono ρ m (1 / 48) 1 (-2) ≤ l₂ → l₂ ≤ mono ρ m 22 1 (-2) → 0 ≤ l₃ → l₃ ≤ mono ρ m 252 1 (-3) →
    mono ρ m (1 / 205) (-3) 4 ≤ l → l ≤ mono ρ m 10 (-3) 4 → 0 ≤ Λ → Λ ≤ mono ρ m 27 1 (-1) →
    0 ≤ w → w ≤ m →
    l₂ ^ (-(1 / 2 : ℝ)) * (Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) +
        l ^ (-(1 / 3 : ℝ)) + 1) + l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) + Real.log (2 + w * l₂) +
      w * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) ≤
    C₀ * (mono ρ m 1 (2 / 7) (2 / 7) + mono ρ m 1 (13 / 28) (-(1 / 28)) +
      mono ρ m 1 (1 / 2) (-(1 / 3)) + mono ρ m 1 (-(1 / 2)) 1 + Real.log (2 + ρ) + 1 +
      mono ρ m 1 (2 / 5) 0) := by
  set c₁ : ℝ := (1 / 48) ^ (-(1 / 2 : ℝ)) with hc₁
  set c₂ : ℝ := 27 * 10 ^ (1 / 14 : ℝ)
  set c₃ : ℝ := 27 ^ (3 / 4 : ℝ) * (1 / 205) ^ (-(1 / 14 : ℝ))
  set c₄ : ℝ := (1 / 205) ^ (-(1 / 3 : ℝ))
  set c₅ : ℝ := (1 / 48) ^ (-(4 / 5 : ℝ)) * 252 ^ (1 / 5 : ℝ)
  set c₆ : ℝ := 22 ^ (1 / 5 : ℝ) * 252 ^ (1 / 5 : ℝ)
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  have hc₃0 : 0 < c₃ := by positivity
  have hc₄0 : 0 < c₄ := by positivity
  have hc₅0 : 0 < c₅ := by positivity
  have hc₆0 : 0 < c₆ := by positivity
  refine ⟨c₁ * c₂ + c₁ * c₃ + c₁ * c₄ + c₁ + c₅ + 21 + c₆, by positivity,
    fun {ρ m l₂ l₃ l Λ w} hρ1 hm hm1 hl₂ hl₂' hl₃0 hl₃ hl hl' hΛ0 hΛ hw0 hw => ?_⟩
  have hρ : 0 < ρ := by linarith
  have hl₂0 : 0 < l₂ := lt_of_lt_of_le (mono_pos hρ hm (by norm_num)) hl₂
  have hl0 : 0 < l := lt_of_lt_of_le (mono_pos hρ hm (by norm_num)) hl
  -- the factors
  have f1 : l₂ ^ (-(1 / 2 : ℝ)) ≤ mono ρ m c₁ (-(1 / 2)) 1 := by
    have := rpow_le_mono_neg hρ hm (by norm_num) (by norm_num) hl₂ (e := -(1 / 2 : ℝ))
    refine this.trans (le_of_eq (mono_congr rfl (by norm_num) (by norm_num)))
  have f2 : Λ * l ^ (1 / 14 : ℝ) ≤ mono ρ m c₂ (11 / 14) (-(5 / 7)) := by
    have h1 := rpow_le_mono_pos hρ hm hl0.le (by norm_num) (by norm_num) hl' (e := (1 / 14 : ℝ))
    calc Λ * l ^ (1 / 14 : ℝ) ≤ mono ρ m 27 1 (-1) * mono ρ m (10 ^ (1 / 14 : ℝ)) ((-3) * (1 / 14))
          (4 * (1 / 14)) := mul_le_mul hΛ h1 (by positivity) (mono_pos hρ hm (by norm_num)).le
      _ = mono ρ m c₂ (11 / 14) (-(5 / 7)) := by
          rw [mono_mul hρ hm]; exact mono_congr rfl (by norm_num) (by norm_num)
  have f3 : Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) ≤ mono ρ m c₃ (27 / 28) (-(29 / 28)) := by
    have h1 := rpow_le_mono_pos hρ hm hΛ0 (by norm_num) (by norm_num) hΛ (e := (3 / 4 : ℝ))
    have h2 := rpow_le_mono_neg hρ hm (by norm_num) (by norm_num) hl (e := -(1 / 14 : ℝ))
    calc Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) ≤ mono ρ m (27 ^ (3 / 4 : ℝ)) (1 * (3 / 4))
          ((-1) * (3 / 4)) * mono ρ m ((1 / 205) ^ (-(1 / 14 : ℝ))) ((-3) * (-(1 / 14)))
          (4 * (-(1 / 14))) := mul_le_mul h1 h2 (by positivity) (mono_pos hρ hm (by positivity)).le
      _ = mono ρ m c₃ (27 / 28) (-(29 / 28)) := by
          rw [mono_mul hρ hm]; exact mono_congr rfl (by norm_num) (by norm_num)
  have f4 : l ^ (-(1 / 3 : ℝ)) ≤ mono ρ m c₄ 1 (-(4 / 3)) := by
    have := rpow_le_mono_neg hρ hm (by norm_num) (by norm_num) hl (e := -(1 / 3 : ℝ))
    exact this.trans (le_of_eq (mono_congr rfl (by norm_num) (by norm_num)))
  have f5 : l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) ≤ mono ρ m c₅ (-(1 / 2)) 1 := by
    have h1 := rpow_le_mono_neg hρ hm (by norm_num) (by norm_num) hl₂ (e := -(4 / 5 : ℝ))
    have h2 := rpow_le_mono_pos hρ hm hl₃0 (by norm_num) (by norm_num) hl₃ (e := (1 / 5 : ℝ))
    calc l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) ≤ mono ρ m ((1 / 48) ^ (-(4 / 5 : ℝ))) (1 * (-(4 /
        5)))
          ((-2) * (-(4 / 5))) * mono ρ m (252 ^ (1 / 5 : ℝ)) (1 * (1 / 5)) ((-3) * (1 / 5)) :=
          mul_le_mul h1 h2 (by positivity) (mono_pos hρ hm (by positivity)).le
      _ = mono ρ m c₅ (-(3 / 5)) 1 := by
          rw [mono_mul hρ hm]; exact mono_congr rfl (by norm_num) (by norm_num)
      _ ≤ mono ρ m c₅ (-(1 / 2)) 1 := mono_exp_le hρ1 hm hc₅0.le (by norm_num)
  have f6 : Real.log (2 + w * l₂) ≤ 21 + Real.log (2 + ρ) := by
    have h1 : w * l₂ ≤ 22 * ρ := by
      have : l₂ ≤ 22 * ρ / m ^ 2 := by
        refine hl₂'.trans (le_of_eq ?_)
        unfold mono
        rw [Real.rpow_one, Real.rpow_neg hm.le, Real.rpow_two]; field_simp
      calc w * l₂ ≤ m * (22 * ρ / m ^ 2) := mul_le_mul hw this hl₂0.le hm.le
        _ = 22 * ρ / m := by field_simp
        _ ≤ 22 * ρ := by rw [div_le_iff₀ hm]; nlinarith
    have h2 : Real.log (2 + w * l₂) ≤ Real.log (22 * (2 + ρ)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have h22 : Real.log 22 ≤ 21 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 22 by norm_num); linarith
    linarith
  have f7 : w * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) ≤ mono ρ m c₆ (2 / 5) 0 := by
    have h1 := rpow_le_mono_pos hρ hm hl₂0.le (by norm_num) (by norm_num) hl₂' (e := (1 / 5 : ℝ))
    have h2 := rpow_le_mono_pos hρ hm hl₃0 (by norm_num) (by norm_num) hl₃ (e := (1 / 5 : ℝ))
    have hwm : w ≤ mono ρ m 1 0 1 := by unfold mono; simp; exact hw
    have p1 : 0 ≤ l₂ ^ (1 / 5 : ℝ) := by positivity
    have p2 : 0 ≤ l₃ ^ (1 / 5 : ℝ) := by positivity
    calc w * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) ≤ mono ρ m 1 0 1 *
          mono ρ m (22 ^ (1 / 5 : ℝ)) (1 * (1 / 5)) ((-2) * (1 / 5)) *
          mono ρ m (252 ^ (1 / 5 : ℝ)) (1 * (1 / 5)) ((-3) * (1 / 5)) := by
          refine mul_le_mul (mul_le_mul hwm h1 p1 (mono_pos hρ hm (by norm_num)).le) h2 p2
            (mul_nonneg (mono_pos hρ hm (by norm_num)).le (mono_pos hρ hm (by positivity)).le)
      _ = mono ρ m c₆ (2 / 5) 0 := by
          rw [mono_mul hρ hm, mono_mul hρ hm]; exact mono_congr (by ring) (by norm_num) (by
              norm_num)
  have h0 : 0 ≤ Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) + l ^ (-(1 / 3 :
      ℝ)) + 1 := by
    have := mul_nonneg hΛ0 (Real.rpow_nonneg hl0.le (1 / 14 : ℝ))
    have := mul_nonneg (Real.rpow_nonneg hΛ0 (3 / 4 : ℝ)) (Real.rpow_nonneg hl0.le (-(1 / 14) : ℝ))
    have := Real.rpow_nonneg hl0.le (-(1 / 3) : ℝ)
    linarith
  exact combine_mono hρ hm hc₁0 hc₂0 hc₃0 hc₄0 hc₅0 hc₆0 (Real.rpow_nonneg hl₂0.le _)
    (Real.log_nonneg (by linarith)) f1 f2 f3 f4 f5 f6 f7 h0

private lemma mono_1_m2 {ρ m c : ℝ} (hm : 0 < m) : mono ρ m c 1 (-2) = c * ρ / m ^ 2 := by
  unfold mono; rw [Real.rpow_one, Real.rpow_neg hm.le, Real.rpow_two]; field_simp

private lemma mono_1_m3 {ρ m c : ℝ} (hm : 0 < m) : mono ρ m c 1 (-3) = c * ρ / m ^ 3 := by
  unfold mono
  rw [Real.rpow_one, Real.rpow_neg hm.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]; field_simp

private lemma mono_m3_4 {ρ m c : ℝ} (hρ : 0 < ρ) : mono ρ m c (-3) 4 = c * m ^ 4 / ρ ^ 3 := by
  unfold mono
  rw [Real.rpow_neg hρ.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp

private lemma mono_1_m1 {ρ m c : ℝ} (hm : 0 < m) : mono ρ m c 1 (-1) = c * ρ / m := by
  unfold mono; rw [Real.rpow_one, Real.rpow_neg hm.le, Real.rpow_one]; field_simp

/- The parameters of the raw bound in monomial form. -/
private lemma params_mono {K a b r m : ℝ} (hK : 0 < K) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (ha1 : m / 2 ≤ a) (ha2 : a ≤ m) (hb : b ≤ 2 * m) (hab : a < b) :
    let X := Real.sqrt (K / m)
    let ρ := r * X
    mono ρ m (1 / 48) 1 (-2) ≤ 27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2 ∧
    27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2 ≤ mono ρ m 22 1 (-2) ∧
    63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3 ≤ mono ρ m 252 1 (-3) ∧
    mono ρ m (1 / 205) (-3) 4 ≤ 10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11) ∧
    10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11) ≤ mono ρ m 10 (-3) 4 ∧
    21 / 20 * (r * (3 * Real.sqrt (K / a) ^ 5 / (4 * K ^ 2))) ≤ 26 * ρ / m ^ 2 := by
  intro X ρ
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hX0 : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hX2 : X ^ 2 = K / m := Real.sq_sqrt (by positivity)
  have hKX : K = X ^ 2 * m := by rw [hX2]; field_simp
  have hρ0 : 0 < ρ := by positivity
  -- comparisons of the square roots with `X`
  have hA1 : X ≤ Real.sqrt (K / a) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hK.le ha0 ha2)
  have hA2 : Real.sqrt (K / a) ≤ 2 * X := by
    rw [show 2 * X = Real.sqrt (4 * (K / m)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt
    rw [show 4 * (K / m) = K / (m / 4) by field_simp]
    exact div_le_div_of_nonneg_left hK.le (by linarith) (by linarith)
  have hB1 : X / 2 ≤ Real.sqrt (K / b) := by
    rw [show X / 2 = Real.sqrt ((K / m) / 4) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt
    rw [show K / m / 4 = K / (4 * m) by field_simp]
    exact div_le_div_of_nonneg_left hK.le hb0 (by linarith)
  have hB2 : Real.sqrt (K / b) ≤ 2 * X := le_trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left hK.le ha0 hab.le)) hA2
  rw [mono_1_m2 hm0, mono_1_m2 hm0, mono_1_m3 hm0, mono_m3_4 hρ0, mono_m3_4 hρ0]
  simp only [ρ]
  generalize Real.sqrt (K / a) = SA at hA1 hA2 hB2 ⊢
  generalize Real.sqrt (K / b) = SB at hB1 hB2 ⊢
  rw [hKX]
  have hr0 : 0 < r := by linarith
  have P := mul_pos (mul_pos hr0 (pow_pos hX0 5)) (pow_pos hm0 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : (X / 2) ^ 5 ≤ SB ^ 5 := pow_le_pow_left₀ (by positivity) hB1 5
    have h5' := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 27 / 40 * r * m ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h5 : SB ^ 5 ≤ (2 * X) ^ 5 := pow_le_pow_left₀ (by linarith [hB1, hX0]) hB2 5
    have h5' := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 27 / 40 * r * m ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h7 : SA ^ 7 ≤ (2 * X) ^ 7 := pow_le_pow_left₀ (by linarith) hA2 7
    have h7' := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 63 / 32 * r * m ^ 3)
    have P' := mul_pos (mul_pos hr0 (pow_pos hX0 7)) (pow_pos hm0 3)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hSA : 0 < SA := lt_of_lt_of_le hX0 hA1
    have h11 : SA ^ 11 ≤ (2 * X) ^ 11 := pow_le_pow_left₀ hSA.le hA2 11
    have h11' := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 1 / 205 * m ^ 4 * r ^ 3)
    have P' := mul_pos (mul_pos (pow_pos hr0 3) (pow_pos hX0 11)) (pow_pos hm0 4)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hSA : 0 < SA := lt_of_lt_of_le hX0 hA1
    have h11 : X ^ 11 ≤ SA ^ 11 := pow_le_pow_left₀ hX0.le hA1 11
    have h11' := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 10 * m ^ 4 * r ^ 3)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h5 : SA ^ 5 ≤ (2 * X) ^ 5 := pow_le_pow_left₀ (by linarith) hA2 5
    have h5' := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 63 / 80 * r * m ^ 2)
    rw [show 21 / 20 * (r * (3 * SA ^ 5 / (4 * (X ^ 2 * m) ^ 2))) =
      63 / 80 * r * SA ^ 5 / (X ^ 4 * m ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/- The raw bound is nonnegative, for `l₂, l > 0` and `l₃, Λ, w ≥ 0`. -/
private lemma raw_nonneg {l₂ l₃ l Λ w : ℝ} (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃) (hl : 0 < l) (hΛ : 0 ≤ Λ)
    (hw : 0 ≤ w) :
    0 ≤ l₂ ^ (-(1 / 2 : ℝ)) * (Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) +
        l ^ (-(1 / 3 : ℝ)) + 1) + l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) + Real.log (2 + w * l₂) +
      w * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) := by
  have h1 : 0 ≤ w * l₂ := mul_nonneg hw hl₂.le
  have hlog := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + w * l₂)
  have := mul_nonneg hΛ (Real.rpow_nonneg hl.le (1 / 14 : ℝ))
  have := mul_nonneg (Real.rpow_nonneg hΛ (3 / 4 : ℝ)) (Real.rpow_nonneg hl.le (-(1 / 14) : ℝ))
  have := Real.rpow_nonneg hl.le (-(1 / 3) : ℝ)
  have h2 : 0 ≤ Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) + l ^ (-(1 / 3 :
      ℝ)) + 1 := by
    linarith
  have h3 := mul_nonneg (Real.rpow_nonneg hl₂.le (-(1 / 2) : ℝ)) h2
  have h4 := mul_nonneg (Real.rpow_nonneg hl₂.le (-(4 / 5) : ℝ)) (Real.rpow_nonneg hl₃ (1 / 5 : ℝ))
  have h5 := mul_nonneg (mul_nonneg hw (Real.rpow_nonneg hl₂.le (1 / 5 : ℝ)))
    (Real.rpow_nonneg hl₃ (1 / 5 : ℝ))
  linarith

/- The last step of `norm_sum_dual_diff_le`. -/
private lemma final_mul {C₁ C₀ R Mo : ℝ} (hR0 : 0 ≤ R) (hRM : R ≤ C₀ * Mo) :
    C₁ * R ≤ max C₁ 0 * C₀ * Mo :=
  calc C₁ * R ≤ max C₁ 0 * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
    _ ≤ max C₁ 0 * (C₀ * Mo) := mul_le_mul_of_nonneg_left hRM (le_max_right _ _)
    _ = _ := by ring

/- The conversion of the raw bound to monomials. -/
private lemma tail_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {K h a b r : ℝ} {M' : ℕ}, 0 < K → 0 < h → 1 ≤ r →
    (1 : ℝ) ≤ M' → (M' : ℝ) / 2 ≤ a → a ≤ M' → b ≤ 2 * M' → a < b → 0 < a → 100 * r ≤ a →
    h ^ 2 ≤ 1 / 100 * (K / (b + r)) → (M' : ℝ) ≤ Real.sqrt (K / M') → b - a ≤ M' →
    0 ≤ (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (-(1 / 2 : ℝ)) *
          ((dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) *
              (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (1 / 14 : ℝ) +
            (dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) ^ (3 / 4 : ℝ) *
              (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (-(1 / 14 : ℝ)) +
            (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (-(1 / 3 : ℝ)) + 1) +
        (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (-(4 / 5 : ℝ)) *
          (63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3) ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2)) +
        (b - a) * (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (1 / 5 : ℝ) *
          (63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3) ^ (1 / 5 : ℝ) ∧
    (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (-(1 / 2 : ℝ)) *
          ((dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) *
              (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (1 / 14 : ℝ) +
            (dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) ^ (3 / 4 : ℝ) *
              (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (-(1 / 14 : ℝ)) +
            (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (-(1 / 3 : ℝ)) + 1) +
        (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (-(4 / 5 : ℝ)) *
          (63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3) ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2)) +
        (b - a) * (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (1 / 5 : ℝ) *
          (63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3) ^ (1 / 5 : ℝ) ≤
      C₀ * (mono (r * Real.sqrt (K / M')) M' 1 (2 / 7) (2 / 7) +
        mono (r * Real.sqrt (K / M')) M' 1 (13 / 28) (-(1 / 28)) +
        mono (r * Real.sqrt (K / M')) M' 1 (1 / 2) (-(1 / 3)) +
        mono (r * Real.sqrt (K / M')) M' 1 (-(1 / 2)) 1 + Real.log (2 + r * Real.sqrt (K /
            M')) + 1 +
        mono (r * Real.sqrt (K / M')) M' 1 (2 / 5) 0) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := raw_to_mono
  refine ⟨C₀, hC₀0, fun {K h a b r M'} hK hh hr1 hm1 ha1 ha2 hb hab ha0 hra hρ' hXM hw => ?_⟩
  set X := Real.sqrt (K / M') with hX
  set ρ := r * X with hρdef
  have hm0 : (0 : ℝ) < M' := by linarith
  have hρ1 : 1 ≤ ρ := by
    have : (M' : ℝ) ≤ ρ := by
      calc (M' : ℝ) ≤ X := hXM
        _ = 1 * X := (one_mul X).symm
        _ ≤ r * X := mul_le_mul_of_nonneg_right hr1 (by linarith)
    linarith
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := params_mono (K := K) (a := a) (b := b) (r := r) (m :=
      M') hK hr1
    hm1 ha1 ha2 hb hab
  obtain ⟨hΛ0, hΛ1⟩ := Lambda_le hK hh (by linarith) ha0 hab hra hρ'
  have hΛ : dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1 ≤ mono ρ M' 27 1 (-1) := by
    rw [mono_1_m1 hm0]
    have h1 : (b - a) * (21 / 20 * (r * (3 * Real.sqrt (K / a) ^ 5 / (4 * K ^ 2)))) ≤
        M' * (26 * ρ / M' ^ 2) :=
      mul_le_mul hw p6 (by positivity) hm0.le
    have h2 : (M' : ℝ) * (26 * ρ / M' ^ 2) = 26 * ρ / M' := by field_simp
    have h3 : 1 ≤ ρ / M' := by
      rw [le_div_iff₀ hm0]
      calc 1 * (M' : ℝ) = M' := one_mul _
        _ ≤ X := hXM
        _ ≤ ρ := by simp only [ρ]; nlinarith [Real.sqrt_nonneg (K / M')]
    have h4 : 27 * ρ / M' = 26 * ρ / M' + ρ / M' := by ring
    linarith
  have hmain := hC₀ (ρ := ρ) (m := M') (l₂ := 27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2)
    (l₃ := 63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3)
    (l := 10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11))
    (Λ := dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) (w := b - a)
    hρ1 hm0 hm1 p1 p2 (by positivity) p3 p4 p5 (by linarith) hΛ (by linarith) hw
  have hraw0 := raw_nonneg (l₂ := 27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2)
    (l₃ := 63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3)
    (l := 10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11))
    (Λ := dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) (w := b - a)
    (lt_of_lt_of_le (mono_pos (by linarith) hm0 (by norm_num)) p1) (by positivity)
    (lt_of_lt_of_le (mono_pos (by linarith) hm0 (by norm_num)) p4) (by linarith) (by linarith)
  exact ⟨hraw0, hmain⟩

/- The differenced dual sums in monomial form, with `ρ = r √(K/M')`. -/
public theorem norm_sum_dual_diff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K h : ℝ} {M' B' r : ℕ}, 0 < K → 0 < h →
    1 ≤ M' → B' ≤ 2 * M' → 1 ≤ r → 200 * r ≤ M' → h ^ 2 ≤ K / (300 * M') →
    (M' : ℝ) ≤ Real.sqrt (K / M') →
    ‖∑ u ∈ Finset.Ico M' (B' - r), cexp (2 * π * (dPhi K h ((u : ℝ) + r) - dPhi K h u) * I)‖ ≤
      C * (mono (r * Real.sqrt (K / M')) M' 1 (2 / 7) (2 / 7) +
        mono (r * Real.sqrt (K / M')) M' 1 (13 / 28) (-(1 / 28)) +
        mono (r * Real.sqrt (K / M')) M' 1 (1 / 2) (-(1 / 3)) +
        mono (r * Real.sqrt (K / M')) M' 1 (-(1 / 2)) 1 + Real.log (2 + r * Real.sqrt (K /
            M')) + 1 +
        mono (r * Real.sqrt (K / M')) M' 1 (2 / 5) 0) := by
  obtain ⟨C₁, hC₁⟩ := norm_sum_dual_diff_raw
  obtain ⟨C₀, hC₀0, hT⟩ := tail_bound
  refine ⟨max C₁ 0 * C₀, by positivity, fun {K h M' B' r} hK hh hM hB hr hrM hρ hXM => ?_⟩
  set X := Real.sqrt (K / M') with hX
  set ρ := (r : ℝ) * X with hρdef
  have hm0 : (0 : ℝ) < M' := by exact_mod_cast hM
  have hm1 : (1 : ℝ) ≤ M' := by exact_mod_cast hM
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ1 : 1 ≤ ρ := by
    have : (M' : ℝ) ≤ ρ := by
      calc (M' : ℝ) ≤ X := hXM
        _ = 1 * X := (one_mul X).symm
        _ ≤ r * X := mul_le_mul_of_nonneg_right hr1 (by linarith)
    linarith
  have hM' : ∀ p q : ℝ, 0 ≤ mono ρ M' 1 p q := fun p q => (mono_pos (by linarith) hm0 one_pos).le
  have hRHS0 : 0 ≤ mono ρ M' 1 (2 / 7) (2 / 7) + mono ρ M' 1 (13 / 28) (-(1 / 28)) +
      mono ρ M' 1 (1 / 2) (-(1 / 3)) + mono ρ M' 1 (-(1 / 2)) 1 + Real.log (2 + ρ) + 1 +
      mono ρ M' 1 (2 / 5) 0 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + ρ by linarith)
    have := hM' (2 / 7) (2 / 7); have := hM' (13 / 28) (-(1 / 28)); have := hM' (1 / 2) (-(1 / 3))
    have := hM' (-(1 / 2)) 1; have := hM' (2 / 5) 0
    linarith
  by_cases hBr : B' - r ≤ M'
  · rw [Finset.Ico_eq_empty_of_le hBr, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) hRHS0
  push Not at hBr
  -- the real interval
  set a : ℝ := M' - 1 / 2 with ha
  set b : ℝ := (B' - r : ℕ) - 1 / 2 with hb
  have hBr' : ((B' - r : ℕ) : ℝ) = (B' : ℝ) - r := by
    rw [Nat.cast_sub (by omega)]
  have hB2 : ((B' - r : ℕ) : ℝ) ≤ 2 * M' := by exact_mod_cast (by omega : B' - r ≤ 2 * M')
  have hab : a < b := by
    have : (M' : ℝ) + 1 ≤ ((B' - r : ℕ) : ℝ) := by exact_mod_cast hBr
    linarith
  have ha0 : 0 < a := by linarith
  have hb4 : b ≤ 4 * a := by
    have : ((B' - r : ℕ) : ℝ) ≤ 2 * M' := by
      have : B' - r ≤ 2 * M' := by omega
      exact_mod_cast this
    linarith
  have hra : 100 * (r : ℝ) ≤ a := by
    have : (200 : ℝ) * r ≤ M' := by exact_mod_cast hrM
    linarith
  have hρ' : h ^ 2 ≤ 1 / 100 * (K / (b + r)) := by
    refine hρ.trans ?_
    have hbr : b + r ≤ 3 * M' := by
      have : ((B' - r : ℕ) : ℝ) + r ≤ 2 * M' + r := by
        have : B' - r + r ≤ 2 * M' + r := by omega
        exact_mod_cast this
      have : (r : ℝ) ≤ M' := by
        have : (200 : ℝ) * r ≤ M' := by exact_mod_cast hrM
        linarith
      linarith
    rw [show 1 / 100 * (K / (b + r)) = K / (100 * (b + r)) by field_simp]
    exact div_le_div_of_nonneg_left hK.le (by linarith) (by linarith)
  have hraw := hC₁ hK hh hr1 ha0 hab hb4 hra hρ'
  -- the sum over `Ico` is the sum over `Ioc ⌊a⌋ ⌊b⌋`
  have hfa : ⌊a⌋ = (M' : ℤ) - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfb : ⌊b⌋ = ((B' - r : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hsum : ∑ u ∈ Finset.Ico M' (B' - r), cexp (2 * π * (dPhi K h ((u : ℝ) + r) - dPhi K h u) *
      I) =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * (dPhi K h (n + r) - dPhi K h n) * I) := by
    rw [hfa, hfb]
    refine Finset.sum_bij' (fun u _ => (u : ℤ)) (fun n _ => n.toNat) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Ico] at hu; simp only [Finset.mem_Ioc]; omega
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_Ico]; omega
    · intro u _; simp
    · intro n hn; simp only [Finset.mem_Ioc] at hn; omega
    · intro u _; push_cast; ring_nf
  rw [hsum]
  refine hraw.trans ?_
  obtain ⟨hraw0, hmain⟩ := hT (K := K) (h := h) (a := a) (b := b) (r := r) (M' := M') hK hh hr1 hm1
    (by linarith) (by linarith) (by linarith) hab ha0 hra hρ' hXM (by linarith)
  exact final_mul hraw0 hmain

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

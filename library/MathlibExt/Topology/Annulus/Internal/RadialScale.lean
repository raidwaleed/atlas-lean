/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
/-!
# Radial rescalings and round annuli

For `0 < ρ` and `0 < m`, `radialScale ρ m` is the homeomorphism of a real normed space that fixes
the closed ball of radius `ρ` pointwise and stretches the part of every ray outside that ball by
the factor `m`. A round closed annulus is homeomorphic to the product of the unit sphere with the
unit interval.
-/

@[expose] public section

open Metric Set
open scoped unitInterval

namespace MathlibExt.Topology.Annulus.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- A map with Lipschitz constant less than one, added to the identity of a complete space, gives a
-- homeomorphism.
theorem exists_homeomorph_id_add [CompleteSpace E] {q : E → E} {K : NNReal} (hq : LipschitzWith K q)
    (hK : K < 1) : ∃ κ : E ≃ₜ E, ∀ x, κ x = x + q x := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact ⟨Homeomorph.refl E, fun x => Subsingleton.elim _ _⟩
  have h1 : ApproximatesLinearOn (fun x => x + q x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ K := by
    intro x _ y _
    have h2 : x + q x - (y + q y) - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y) =
        q x - q y := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id]
      abel
    rw [h2]
    exact hq.norm_sub_le x y
  have h3 : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊ = 1 := by
    ext
    exact ContinuousLinearMap.norm_id
  exact ⟨h1.toHomeomorph _ (Or.inr (by rw [h3, inv_one]; exact hK)), fun _ => rfl⟩

-- The underlying map of `radialScale`: the point `x` is multiplied by
-- `1 + (m - 1) * max 0 (‖x‖ - ρ) / max ‖x‖ ρ`.
@[nolint docBlame]
noncomputable def radialScaleFun (ρ m : ℝ) (x : E) : E :=
  (1 + (m - 1) * (max 0 (‖x‖ - ρ) / max ‖x‖ ρ)) • x

private theorem radialScaleFun_of_le {ρ m : ℝ} {x : E} (hx : ‖x‖ ≤ ρ) : radialScaleFun ρ m x =
    x := by
  rw [radialScaleFun, max_eq_left (by linarith), zero_div, mul_zero, add_zero, one_smul]

private theorem radialScaleFun_of_ge {ρ m : ℝ} (hρ : 0 < ρ) {x : E} (hx : ρ ≤ ‖x‖) :
    radialScaleFun ρ m x = ((ρ + m * (‖x‖ - ρ)) / ‖x‖) • x := by
  have hx0 : ‖x‖ ≠ 0 := (hρ.trans_le hx).ne'
  rw [radialScaleFun, max_eq_right (by linarith), max_eq_left hx]
  congr 1
  field_simp
  ring

private theorem norm_radialScaleFun_of_ge {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) {x : E}
    (hx : ρ ≤ ‖x‖) :
    ‖radialScaleFun ρ m x‖ = ρ + m * (‖x‖ - ρ) := by
  have hx0 : 0 < ‖x‖ := hρ.trans_le hx
  rw [radialScaleFun_of_ge hρ hx, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hx0.ne']

-- The radial scaling is continuous.
theorem continuous_radialScaleFun {ρ m : ℝ} (hρ : 0 < ρ) :
    Continuous (radialScaleFun ρ m : E → E) := by
  unfold radialScaleFun
  have h : ∀ x : E, max ‖x‖ ρ ≠ 0 := fun x => (lt_max_of_lt_right hρ).ne'
  fun_prop (disch := exact h _)

-- The radial scaling with the inverse factor is an inverse.
theorem radialScaleFun_inv_radialScaleFun {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (x : E) :
    radialScaleFun ρ m⁻¹ (radialScaleFun ρ m x) = x := by
  rcases le_total ‖x‖ ρ with hx | hx
  · rw [radialScaleFun_of_le hx, radialScaleFun_of_le hx]
  · have hx0 : 0 < ‖x‖ := hρ.trans_le hx
    have hn := norm_radialScaleFun_of_ge hρ hm hx
    have h1 : 0 ≤ m * (‖x‖ - ρ) := mul_nonneg hm.le (by linarith)
    rw [radialScaleFun_of_ge hρ (x := radialScaleFun ρ m x) (by rw [hn]; linarith), hn,
      radialScaleFun_of_ge hρ hx, smul_smul]
    have h2 : (ρ + m⁻¹ * (ρ + m * (‖x‖ - ρ) - ρ)) / (ρ + m * (‖x‖ - ρ)) *
        ((ρ + m * (‖x‖ - ρ)) / ‖x‖) = 1 := by
      have h3 : ρ + m * (‖x‖ - ρ) ≠ 0 := by positivity
      field_simp
      ring
    rw [h2, one_smul]

-- The homeomorphism of a real normed space that fixes the closed ball of radius `ρ` pointwise and
-- stretches the part of every ray outside that ball by the factor `m`.
@[nolint docBlame]
noncomputable def radialScale (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m) : E ≃ₜ E where
  toFun := radialScaleFun ρ m
  invFun := radialScaleFun ρ m⁻¹
  left_inv := radialScaleFun_inv_radialScaleFun hρ hm
  right_inv x := by
    simpa only [inv_inv] using radialScaleFun_inv_radialScaleFun hρ (inv_pos.2 hm) x
  continuous_toFun := continuous_radialScaleFun hρ
  continuous_invFun := continuous_radialScaleFun hρ

-- The radial scaling is the identity on the ball of radius `ρ`.
theorem radialScale_apply_of_le {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) {x : E} (hx : ‖x‖ ≤ ρ) :
    radialScale ρ m hρ hm x = x :=
  radialScaleFun_of_le hx

-- The norm after the radial scaling outside of the ball of radius `ρ`.
theorem norm_radialScale_of_ge {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) {x : E} (hx : ρ ≤ ‖x‖) :
    ‖radialScale ρ m hρ hm x‖ = ρ + m * (‖x‖ - ρ) :=
  norm_radialScaleFun_of_ge hρ hm hx

-- `radialScale` maps the closed ball of radius `r ≥ ρ` onto that of radius `ρ + m * (r - ρ)`.
theorem norm_radialScale_le_iff {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) {r : ℝ} (hr : ρ ≤ r) {x : E} :
    ‖radialScale ρ m hρ hm x‖ ≤ ρ + m * (r - ρ) ↔ ‖x‖ ≤ r := by
  rcases le_total ‖x‖ ρ with hx | hx
  · rw [radialScale_apply_of_le hρ hm hx]
    have h1 : 0 ≤ m * (r - ρ) := mul_nonneg hm.le (by linarith)
    exact ⟨fun _ => hx.trans hr, fun _ => by linarith⟩
  · rw [norm_radialScale_of_ge hρ hm hx, add_le_add_iff_left, mul_le_mul_iff_right₀ hm,
      sub_le_sub_iff_right]

-- The radius function of `ballPush`. For `0 < a < r` it is piecewise linear with `0 ↦ 0` and
-- `a ↦ b`, and the identity from `r` on.
@[nolint docBlame]
noncomputable def ballPushRadius (a b r t : ℝ) : ℝ :=
  b / a * min t a + (r - b) / (r - a) * (max a (min t r) - a) + max (t - r) 0

-- The underlying map of `ballPush`.
@[nolint docBlame]
noncomputable def ballPushFun (a b r : ℝ) (x : E) : E :=
  (ballPushRadius a b r (max ‖x‖ a) / max ‖x‖ a) • x

section BallPush

variable {a b r : ℝ}

private theorem ballPushRadius_of_le (har : a < r) {t : ℝ} (ht : t ≤ a) :
    ballPushRadius a b r t = b / a * t := by
  rw [ballPushRadius, min_eq_left ht, min_eq_left (ht.trans har.le), max_eq_left ht,
    max_eq_right (by linarith)]
  ring

private theorem ballPushRadius_of_mem (ha : 0 < a) {t : ℝ} (ht : a ≤ t) (htr : t ≤ r) :
    ballPushRadius a b r t = b + (r - b) / (r - a) * (t - a) := by
  rw [ballPushRadius, min_eq_right ht, min_eq_left htr, max_eq_right ht,
    max_eq_right (by linarith), div_mul_cancel₀ _ ha.ne', add_zero]

private theorem ballPushRadius_of_ge (ha : 0 < a) (har : a < r) {t : ℝ} (ht : r ≤ t) :
    ballPushRadius a b r t = t := by
  rw [ballPushRadius, min_eq_right (har.le.trans ht), min_eq_right ht, max_eq_right har.le,
    max_eq_left (by linarith), div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ (by linarith)]
  ring

private theorem le_ballPushRadius (ha : 0 < a) (har : a < r) (hbr : b < r) {t : ℝ} (ht : a ≤ t) :
    b ≤ ballPushRadius a b r t := by
  rcases le_total t r with htr | htr
  · rw [ballPushRadius_of_mem ha ht htr]
    have : 0 ≤ (r - b) / (r - a) * (t - a) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · rw [ballPushRadius_of_ge ha har htr]
    linarith

private theorem ballPushRadius_ballPushRadius (ha : 0 < a) (hb : 0 < b) (har : a < r) (hbr : b < r)
    {t : ℝ}
    (ht : a ≤ t) : ballPushRadius b a r (ballPushRadius a b r t) = t := by
  have h1 := le_ballPushRadius ha har hbr ht
  rcases le_total t r with htr | htr
  · have h2 : ballPushRadius a b r t ≤ r := by
      rw [ballPushRadius_of_mem ha ht htr]
      have h3 : (r - b) / (r - a) * (t - a) ≤ (r - b) / (r - a) * (r - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
      rw [div_mul_cancel₀ _ (by linarith)] at h3
      linarith
    rw [ballPushRadius_of_mem hb h1 h2, ballPushRadius_of_mem ha ht htr]
    have h3 : r - a ≠ 0 := by linarith
    have h4 : r - b ≠ 0 := by linarith
    field_simp
    ring
  · rw [ballPushRadius_of_ge ha har htr, ballPushRadius_of_ge hb hbr htr]

private theorem ballPushFun_of_le (ha : 0 < a) (har : a < r) {x : E} (hx : ‖x‖ ≤ a) :
    ballPushFun a b r x = (b / a) • x := by
  rw [ballPushFun, max_eq_right hx, ballPushRadius_of_le har le_rfl, mul_div_assoc,
    div_self ha.ne', mul_one]

private theorem ballPushFun_of_ge {x : E} (hx : a ≤ ‖x‖) :
    ballPushFun a b r x = (ballPushRadius a b r ‖x‖ / ‖x‖) • x := by
  rw [ballPushFun, max_eq_left hx]

private theorem norm_ballPushFun_of_ge (ha : 0 < a) (hb : 0 < b) (har : a < r) (hbr : b < r) {x : E}
    (hx : a ≤ ‖x‖) : ‖ballPushFun a b r x‖ = ballPushRadius a b r ‖x‖ := by
  have h1 := le_ballPushRadius ha har hbr hx
  have h2 : 0 < ‖x‖ := ha.trans_le hx
  rw [ballPushFun_of_ge hx, norm_smul,
    Real.norm_of_nonneg (div_nonneg (hb.le.trans h1) h2.le), div_mul_cancel₀ _ h2.ne']

-- The radial push of balls is continuous.
theorem continuous_ballPushFun (ha : 0 < a) : Continuous (ballPushFun a b r : E → E) := by
  unfold ballPushFun ballPushRadius
  have h : ∀ x : E, max ‖x‖ a ≠ 0 := fun x => (lt_max_of_lt_right ha).ne'
  fun_prop (disch := exact h _)

-- The radial push in the opposite direction is an inverse.
theorem ballPushFun_ballPushFun (ha : 0 < a) (hb : 0 < b) (har : a < r) (hbr : b < r) (x : E) :
    ballPushFun b a r (ballPushFun a b r x) = x := by
  rcases le_total ‖x‖ a with hx | hx
  · have h1 : ‖(b / a) • x‖ ≤ b := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left hx hb.le
    rw [ballPushFun_of_le ha har hx, ballPushFun_of_le hb hbr h1, smul_smul]
    have h2 : a / b * (b / a) = 1 := by field_simp
    rw [h2, one_smul]
  · have h1 := le_ballPushRadius ha har hbr hx
    have h2 : 0 < ‖x‖ := ha.trans_le hx
    have hn := norm_ballPushFun_of_ge ha hb har hbr hx
    rw [ballPushFun_of_ge (x := ballPushFun a b r x) (by rw [hn]; exact h1), hn,
      ballPushRadius_ballPushRadius ha hb har hbr hx, ballPushFun_of_ge hx, smul_smul]
    have h3 : ‖x‖ / ballPushRadius a b r ‖x‖ * (ballPushRadius a b r ‖x‖ / ‖x‖) = 1 := by
      have h4 : ballPushRadius a b r ‖x‖ ≠ 0 := by linarith
      field_simp
    rw [h3, one_smul]

-- For `0 < a < r` and `0 < b < r`, a homeomorphism of a real normed space that is the identity off
-- the open ball of radius `r` and scales the closed ball of radius `a` onto that of radius `b`.
@[nolint docBlame]
noncomputable def ballPush (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (har : a < r) (hbr : b < r) :
    E ≃ₜ E where
  toFun := ballPushFun a b r
  invFun := ballPushFun b a r
  left_inv := ballPushFun_ballPushFun ha hb har hbr
  right_inv := ballPushFun_ballPushFun hb ha hbr har
  continuous_toFun := continuous_ballPushFun ha
  continuous_invFun := continuous_ballPushFun hb

-- The radial push is the identity outside of the ball of radius `r`.
theorem ballPush_apply_of_ge (ha : 0 < a) (hb : 0 < b) (har : a < r) (hbr : b < r) {x : E}
    (hx : r ≤ ‖x‖) : ballPush a b r ha hb har hbr x = x := by
  have h2 : 0 < ‖x‖ := (ha.trans har).trans_le hx
  change ballPushFun a b r x = x
  rw [ballPushFun_of_ge (har.le.trans hx), ballPushRadius_of_ge ha har hx, div_self h2.ne',
    one_smul]

-- The radial push sends the ball of radius `a` to the ball of radius `b`.
theorem norm_ballPush_le (ha : 0 < a) (hb : 0 < b) (har : a < r) (hbr : b < r) {x : E}
    (hx : ‖x‖ ≤ a) : ‖ballPush a b r ha hb har hbr x‖ ≤ b := by
  change ‖ballPushFun a b r x‖ ≤ b
  rw [ballPushFun_of_le ha har hx, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_left hx hb.le

end BallPush

-- The round closed annulus `{x | 1 ≤ ‖x‖ ≤ R}` is homeomorphic to the product of the unit sphere
-- with the unit interval.
@[nolint docBlame]
noncomputable def roundAnnulusHomeomorph {R : ℝ} (hR : 1 < R) :
    ↥(closedBall (0 : E) R \ ball 0 1) ≃ₜ sphere (0 : E) 1 × I where
  toFun x := (⟨‖(x : E)‖⁻¹ • (x : E), by
      have h1 : 1 ≤ ‖(x : E)‖ := by simpa using x.2.2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by positivity)]⟩,
    ⟨(‖(x : E)‖ - 1) / (R - 1), by
      have h1 : 1 ≤ ‖(x : E)‖ := by simpa using x.2.2
      have h2 : ‖(x : E)‖ ≤ R := by simpa using x.2.1
      have h3 : 0 < R - 1 := by linarith
      exact ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩⟩)
  invFun p := ⟨(1 + (p.2 : ℝ) * (R - 1)) • (p.1 : E), by
    have h1 : ‖(p.1 : E)‖ = 1 := by simp
    have h2 := p.2.2.1
    have h3 := p.2.2.2
    have h4 : 0 < R - 1 := by linarith
    have h5 : 0 ≤ (p.2 : ℝ) * (R - 1) := mul_nonneg h2 h4.le
    have h6 : (p.2 : ℝ) * (R - 1) ≤ 1 * (R - 1) := mul_le_mul_of_nonneg_right h3 h4.le
    have h7 : ‖(1 + (p.2 : ℝ) * (R - 1)) • (p.1 : E)‖ = 1 + (p.2 : ℝ) * (R - 1) := by
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, h7]; linarith
    · rw [mem_ball_zero_iff, h7]; linarith⟩
  left_inv x := by
    have h1 : 1 ≤ ‖(x : E)‖ := by simpa using x.2.2
    have h3 : R - 1 ≠ 0 := by linarith
    ext1
    simp only
    rw [div_mul_cancel₀ _ h3, add_sub_cancel, smul_smul, mul_inv_cancel₀ (by positivity),
      one_smul]
  right_inv p := by
    have h1 : ‖(p.1 : E)‖ = 1 := by simp
    have h2 := p.2.2.1
    have h4 : 0 < R - 1 := by linarith
    have h5 : 0 ≤ (p.2 : ℝ) * (R - 1) := mul_nonneg h2 h4.le
    have h7 : ‖(1 + (p.2 : ℝ) * (R - 1)) • (p.1 : E)‖ = 1 + (p.2 : ℝ) * (R - 1) := by
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only
      rw [h7, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    · simp only
      rw [h7, add_sub_cancel_left, mul_div_cancel_right₀ _ h4.ne']
  continuous_toFun := by
    have h : ∀ x : ↥(closedBall (0 : E) R \ ball 0 1), ‖(x : E)‖ ≠ 0 := fun x => by
      have h1 : 1 ≤ ‖(x : E)‖ := by simpa using x.2.2
      positivity
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (continuous_subtype_val.norm.inv₀ h).smul continuous_subtype_val
    · fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

end MathlibExt.Topology.Annulus.Internal

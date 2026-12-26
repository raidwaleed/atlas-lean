/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ContinuumLimsupConstant.Interpolation
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Small disks along a connected set

A secant bound keeps the growth function large on a slightly enlarged band. It also puts the
initial point of the connected set outside the disk, so that every required sampling distance
occurs. The number of interpolation nodes increases linearly with the growth level.
-/

open Filter Set Real
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {K J k u η c B : ℝ}

private lemma scale_choice (hJ : 0 < J) (hk : 0 < k) (hku : k < u) (hu : u < K) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ 4 * η ≤ 1 ∧ u ≤ K * (1 - η * J) ∧
      c * log 192 < u - k ∧ c * log (4 * η) ≤ -(J + k + 1) := by
  have hK := (hk.trans hku).trans hu
  have hlog := log_pos (by norm_num : (1 : ℝ) < 192)
  obtain ⟨c, hc, hc'⟩ := exists_between (div_pos (sub_pos.mpr hku) hlog)
  obtain ⟨η, hη, hη'⟩ := exists_between (show 0 < min (1 / 4 : ℝ)
    (min ((K - u) / (K * J)) (exp (-(J + k + 1) / c) / 4)) by
      exact lt_min (by norm_num)
        (lt_min (div_pos (sub_pos.mpr hu) (mul_pos hK hJ)) (by positivity)))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hη'
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
  refine ⟨c, η, hc, hη, by linarith, ?_, (lt_div_iff₀ hlog).mp hc', ?_⟩
  · linarith [(lt_div_iff₀ (mul_pos hK hJ)).mp h₃]
  rw [mul_comm c, ← le_div_iff₀ hc, log_le_iff_le_exp (by positivity)]
  linarith

private lemma power_sum (hc : 0 < c) (hη : 0 < η) (hη' : 4 * η ≤ 1)
    (h₁ : c * log 192 < u - k) (h₂ : c * log (4 * η) ≤ -(J + k + 1)) :
    ∀ᶠ B : ℝ in atTop, (4 * η) ^ ⌈c * B⌉₊ * exp (J * B) +
      192 ^ ⌈c * B⌉₊ * exp (-u * B) ≤ exp (-k * B) := by
  have hp : 0 < u - k - c * log 192 := by linarith
  filter_upwards [eventually_ge_atTop (log 2), eventually_gt_atTop 0,
    eventually_ge_atTop ((log 192 + log 2) / (u - k - c * log 192))] with B hB hb hB'
  have hlog := log_pos (by norm_num : (1 : ℝ) < 192)
  have ha := log_nonpos (by positivity : 0 ≤ 4 * η) hη'
  let n := ⌈c * B⌉₊
  have he {x y : ℝ} (hx : 0 < x) (h : (n : ℝ) * log x + y ≤ -k * B - log 2) :
      x ^ n * exp y ≤ exp (-k * B) / 2 := by
    have heq : x ^ n = exp ((n : ℝ) * log x) := by rw [exp_nat_mul, exp_log hx]
    rw [heq, ← exp_add, ← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_sub, exp_le_exp]
    exact h
  have hs : (4 * η) ^ n * exp (J * B) ≤ exp (-k * B) / 2 := by
    apply he (by positivity)
    have hce : c * B ≤ (n : ℝ) := Nat.le_ceil _
    linarith [mul_le_mul_of_nonpos_right hce ha, mul_le_mul_of_nonneg_right h₂ hb.le]
  have ht : 192 ^ n * exp (-u * B) ≤ exp (-k * B) / 2 := by
    apply he (by norm_num)
    have hce : (n : ℝ) < c * B + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_lt_mul_of_pos_right hce hlog, (div_le_iff₀ hp).mp hB']
  exact (add_le_add hs ht).trans_eq (add_halves _)

private lemma secant_lower {L : ℝ → ℝ} {x b : ℝ} (hc : ConvexOn ℝ univ L)
    (hx : x < b) (hB : 0 < B) (hl : B ≤ L x) (hb : L b = J * B) (hη : 0 < η) :
    (1 - η * J) * B ≤ L (x - η * (b - x)) := by
  have h := hc.secant_mono_aux1 (mem_univ _) (mem_univ _)
    (sub_lt_self x (mul_pos hη (sub_pos.mpr hx))) hx
  rw [hb] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx)
  have h' : B ≤ (1 + η) * L x := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h' (sub_pos.mpr hx).le]

private lemma sample {L : ℝ → ℝ} {g : ℂ → ℂ} {S : Set ℂ} {Q b : ℝ} {z : ℂ}
    (hK : 0 < K) (hη : 0 < η) (hu : u ≤ K * (1 - η * J)) (hB : 0 < B)
    (hQ : L Q < (1 - η * J) * B) (hc : ConvexOn ℝ univ L) (hm : Monotone L)
    (hb : L b = J * B) (hs : IsPreconnected S) (hstart : ∃ p ∈ S, p.re ≤ Q)
    (hpath : ∀ w ∈ S, Q < w.re → ‖g w‖ ≤ exp (-K * L w.re))
    (hz : z ∈ S) (hx : z.re < b) (hl : B ≤ L z.re) :
    ∀ d ∈ Icc (0 : ℝ) (η * (b - z.re)), ∃ w : ℂ, ‖w - z‖ = d ∧ ‖g w‖ ≤ exp (-u * B) := by
  intro d hd
  have hlow := secant_lower hc hx hB hl hb hη
  have hq := hm.reflect_lt (hQ.trans_le hlow)
  obtain ⟨p, hp, hp'⟩ := hstart
  have hd' : d ≤ ‖p - z‖ := by
    have h := Complex.re_le_norm (z - p)
    rw [Complex.sub_re, norm_sub_rev] at h
    linarith [hd.2]
  obtain ⟨w, hw, hw'⟩ := hs.intermediate_value hz hp
    (f := fun p => ‖p - z‖) (by fun_prop) (show d ∈ Icc ‖z - z‖ ‖p - z‖ from
      ⟨by simpa using hd.1, hd'⟩)
  have hle : z.re - η * (b - z.re) ≤ w.re := by
    have h := Complex.re_le_norm (z - w)
    rw [Complex.sub_re, norm_sub_rev] at h
    linarith [hd.2]
  refine ⟨w, hw', (hpath w hw (hq.trans_le hle)).trans (exp_le_exp.mpr ?_)⟩
  linarith [mul_le_mul_of_nonneg_right hu hB.le,
    mul_le_mul_of_nonneg_left (hlow.trans (hm hle)) hK.le]

/-- Fix `0 < k < K`, `J > 0`, an increasing (not necessarily strictly) convex function `L` on
`ℝ`, a starting real coordinate `Q` and an entire `g` with `‖g z‖ ≤ exp (L z.re)`. There is
`0 < η ≤ 1/4` such that for every sufficiently large `B`, every `b` with `L b = J B`, and every
preconnected set `S` meeting `Re ≤ Q` with `‖g z‖ ≤ exp (-K L z.re)` on `S ∩ {Re > Q}`, one
has `‖g‖ ≤ exp (-k B)` on the closed disk of radius `η (b - Re z)` about any `z ∈ S` with
`Re z < b` and `L (Re z) ≥ B`. -/
public theorem local_disks (hk : 0 < k) (hK : k < K) (hJ : 0 < J) {L : ℝ → ℝ}
    (hc : ConvexOn ℝ univ L) (hm : Monotone L) (Q : ℝ) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hmax : ∀ z : ℂ, ‖g z‖ ≤ exp (L z.re)) :
    ∃ η : ℝ, 0 < η ∧ 4 * η ≤ 1 ∧ ∀ᶠ B : ℝ in atTop, ∀ b : ℝ, L b = J * B →
      ∀ S : Set ℂ, IsPreconnected S → (∃ p ∈ S, p.re ≤ Q) →
      (∀ w ∈ S, Q < w.re → ‖g w‖ ≤ exp (-K * L w.re)) →
      ∀ z ∈ S, z.re < b → B ≤ L z.re →
      ∀ w : ℂ, ‖w - z‖ ≤ η * (b - z.re) → ‖g w‖ ≤ exp (-k * B) := by
  obtain ⟨u, hu, hu'⟩ := exists_between hK
  obtain ⟨c, η, hc', hη, hη', hul, h₁, h₂⟩ := scale_choice hJ hk hu hu'
  have hK' := hk.trans hK
  have hp : 0 < 1 - η * J := pos_of_mul_pos_right ((hk.trans hu).trans_le hul) hK'.le
  refine ⟨η, hη, hη', ?_⟩
  filter_upwards [power_sum hc' hη hη' h₁ h₂, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop hp).eventually (eventually_gt_atTop (L Q))] with B hpow hB hQ
  intro b hb S hs hstart hpath z hz hx hl w hw
  have hR := sub_pos.mpr hx
  have hsamp := sample hK' hη hul hB hQ hc hm hb hs hstart hpath hz hx hl
  have hout (p : ℂ) (h : ‖p - z‖ = b - z.re) : ‖g p‖ ≤ exp (J * B) := by
    rw [← hb]
    refine (hmax p).trans (exp_le_exp.mpr (hm ?_))
    have he := Complex.re_le_norm (p - z)
    rw [Complex.sub_re, h] at he
    linarith
  have hi := disk_interpolate (mul_pos hη hR) (by nlinarith) (exp_pos _).le (exp_pos _).le
    hg hout hsamp (Nat.ceil_pos.mpr (mul_pos hc' hB)) hw
  rw [← mul_assoc, mul_div_cancel_right₀ _ hR.ne'] at hi
  exact hi.trans hpow

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

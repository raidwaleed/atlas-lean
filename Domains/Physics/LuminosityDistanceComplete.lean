/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.Cosmology.FLRW.Distances
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The luminosity distance to second order in redshift -/

open Asymptotics Filter Set Topology

namespace WantedExt.Physics

open Cosmology Cosmology.FLRW Cosmology.FLRW.FriedmannEquation Time

section Helpers

private lemma taylorWithinEval_three {f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs : IsOpen s) (hx₀ : x₀ ∈ s) (x : ℝ) :
    taylorWithinEval f 3 s x₀ x =
      f x₀ + deriv f x₀ * (x - x₀) +
        deriv (deriv f) x₀ / 2 * (x - x₀) ^ 2 +
        deriv (deriv (deriv f)) x₀ / 6 * (x - x₀) ^ 3 := by
  have h1 : iteratedDerivWithin 1 f s x₀ = deriv f x₀ := by
    rw [iteratedDerivWithin_of_isOpen hs hx₀, iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 f s x₀ = deriv (deriv f) x₀ := by
    rw [iteratedDerivWithin_of_isOpen hs hx₀, iteratedDeriv_succ, iteratedDeriv_one]
  have h3 : iteratedDerivWithin 3 f s x₀ = deriv (deriv (deriv f)) x₀ := by
    rw [iteratedDerivWithin_of_isOpen hs hx₀, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul, h1, h2, h3]
  ring

private lemma sin_taylor_third :
    (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) =o[𝓝 0] (fun x : ℝ => x ^ 3) := by
  have h := taylor_isLittleO_univ (n := 3) (x₀ := (0 : ℝ)) Real.contDiff_sin
  have hpol : ∀ x : ℝ, taylorWithinEval Real.sin 3 Set.univ 0 x = x - x ^ 3 / 6 := by
    intro x
    rw [taylorWithinEval_three isOpen_univ (mem_univ 0) x]
    have hcos : deriv Real.cos = fun y : ℝ => -Real.sin y :=
      funext fun y => Real.deriv_cos (x := y)
    have h2 : deriv (deriv Real.sin) 0 = 0 := by
      rw [Real.deriv_sin, hcos]; simp
    have h3 : deriv (deriv (deriv Real.sin)) 0 = -1 := by
      rw [Real.deriv_sin, hcos, (Real.hasDerivAt_sin 0).fun_neg.deriv]; simp
    rw [h2, h3, Real.sin_zero, Real.deriv_sin, Real.cos_zero]
    ring
  simpa only [hpol, sub_zero] using h

private lemma sinh_taylor_third :
    (fun x : ℝ => Real.sinh x - (x + x ^ 3 / 6)) =o[𝓝 0] (fun x : ℝ => x ^ 3) := by
  have h := taylor_isLittleO_univ (n := 3) (x₀ := (0 : ℝ)) Real.contDiff_sinh
  have hpol : ∀ x : ℝ, taylorWithinEval Real.sinh 3 Set.univ 0 x = x + x ^ 3 / 6 := by
    intro x
    rw [taylorWithinEval_three isOpen_univ (mem_univ 0) x]
    have h2 : deriv (deriv Real.sinh) 0 = 0 := by
      rw [Real.deriv_sinh, Real.deriv_cosh]; simp
    have h3 : deriv (deriv (deriv Real.sinh)) 0 = 1 := by
      rw [Real.deriv_sinh, Real.deriv_cosh, Real.deriv_sinh]; simp
    rw [h2, h3, Real.sinh_zero, Real.deriv_sinh, Real.cosh_zero]
    ring
  simpa only [hpol, sub_zero] using h

private lemma transverseComovingDistance_taylor_third (U : FLRW) :
    (fun χ : ℝ => U.transverseComovingDistance χ -
      (χ - U.geometry.curvature / 6 * χ ^ 3)) =o[𝓝 0] (fun χ : ℝ => χ ^ 3) := by
  rcases lt_trichotomy U.geometry.curvature 0 with hKneg | hKzero | hKpos
  · set s : ℝ := √(-U.geometry.curvature)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hKneg)
    have hs_sq : s ^ 2 = -U.geometry.curvature := Real.sq_sqrt (neg_pos.mpr hKneg).le
    have hcomp : Tendsto (fun χ : ℝ => s * χ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul s).tendsto (0 : ℝ)
    have ho := (sinh_taylor_third.comp_tendsto hcomp).const_mul_left (1 / s)
    have hbig : (fun χ : ℝ => (s * χ) ^ 3) =O[𝓝 0] (fun χ : ℝ => χ ^ 3) := by
      have h1 : (fun χ : ℝ => (s * χ) ^ 3) = fun χ => s ^ 3 * χ ^ 3 := by ext χ; ring
      rw [h1]
      exact (isBigO_refl _ _).const_mul_left (s ^ 3)
    refine (ho.trans_isBigO hbig).congr' (Eventually.of_forall fun χ => ?_)
      (Eventually.of_forall fun _ => rfl)
    dsimp only [Function.comp_apply]
    rw [U.transverseComovingDistance_of_curvature_neg hKneg]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hK_eq : U.geometry.curvature = -s ^ 2 := by linarith [hs_sq]
    change 1 / s * (Real.sinh (s * χ) - (s * χ + (s * χ) ^ 3 / 6)) =
      1 / s * Real.sinh (s * χ) - (χ - U.geometry.curvature / 6 * χ ^ 3)
    rw [hK_eq]
    field_simp [hs_ne]
    ring
  · refine (isLittleO_zero _ _).congr' (Eventually.of_forall fun χ => ?_)
      (Eventually.of_forall fun _ => rfl)
    dsimp only
    rw [U.transverseComovingDistance_of_curvature_eq_zero hKzero, hKzero]
    ring
  · set s : ℝ := √U.geometry.curvature
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hKpos
    have hs_sq : s ^ 2 = U.geometry.curvature := Real.sq_sqrt hKpos.le
    have hcomp : Tendsto (fun χ : ℝ => s * χ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul s).tendsto (0 : ℝ)
    have ho := (sin_taylor_third.comp_tendsto hcomp).const_mul_left (1 / s)
    have hbig : (fun χ : ℝ => (s * χ) ^ 3) =O[𝓝 0] (fun χ : ℝ => χ ^ 3) := by
      have h1 : (fun χ : ℝ => (s * χ) ^ 3) = fun χ => s ^ 3 * χ ^ 3 := by ext χ; ring
      rw [h1]
      exact (isBigO_refl _ _).const_mul_left (s ^ 3)
    refine (ho.trans_isBigO hbig).congr' (Eventually.of_forall fun χ => ?_)
      (Eventually.of_forall fun _ => rfl)
    dsimp only [Function.comp_apply]
    rw [U.transverseComovingDistance_of_curvature_pos hKpos]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    change 1 / s * (Real.sin (s * χ) - (s * χ - (s * χ) ^ 3 / 6)) =
      1 / s * Real.sin (s * χ) - (χ - U.geometry.curvature / 6 * χ ^ 3)
    rw [← hs_sq]
    field_simp [hs_ne]

private lemma time_deriv_eq_deriv_comp (f : Time → ℝ) (τ : ℝ) :
    ∂ₜ f ⟨τ⟩ = deriv (fun σ : ℝ => f ⟨σ⟩) τ := by
  by_cases hf : DifferentiableAt ℝ f ⟨τ⟩
  · exact (hasDerivAt_mk_of_differentiableAt hf).deriv.symm
  · have hnot : ¬ DifferentiableAt ℝ (fun σ : ℝ => f ⟨σ⟩) τ := by
      intro hcomp
      apply hf
      have heq : f = (fun σ : ℝ => f ⟨σ⟩) ∘ toRealCLE := rfl
      rw [heq]
      exact hcomp.comp (⟨τ⟩ : Time) toRealCLE.differentiableAt
    rw [Time.deriv_eq, fderiv_zero_of_not_differentiableAt hf,
      deriv_zero_of_not_differentiableAt hnot]
    rfl

private lemma isLittleO_pow_succ_of_le {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Tendsto u l (𝓝 0)) (k : ℕ) (hk : 4 ≤ k) :
    (fun x => u x ^ k) =o[l] (fun x => u x ^ 3) := by
  have h1 : (fun x => u x ^ k) = fun x => u x ^ (k - 3) * u x ^ 3 := by
    ext x
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [h1]
  have hpow : Tendsto (fun x => u x ^ (k - 3)) l (𝓝 0) := by
    simpa [zero_pow (by omega : k - 3 ≠ 0)] using hu.pow (k - 3)
  simpa using (isLittleO_one_iff ℝ |>.mpr hpow).mul_isBigO (isBigO_refl (fun x => u x ^ 3) l)

private lemma isBigO_pow_three_one {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Tendsto u l (𝓝 0)) :
    (fun x => u x ^ 3) =O[l] u := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with τ hτ
  rw [Real.dist_eq, sub_zero] at hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
  calc |u τ| ^ 3 = |u τ| ^ 2 * |u τ| := by ring
    _ ≤ 1 * |u τ| := by gcongr; nlinarith [abs_nonneg (u τ)]
    _ = |u τ| := one_mul _

/-- Purely algebraic third-order asymptotic combination: given `zR = Pz(u) + o(u³)` and
`a₀ S_K(χR) = PSK(u) + o(u³)`, deduces `(1 + zR) a₀ S_K(χR) - (c/H₀)(zR + (1-q₀)/2 zR² - C3 zR³)
= o(zR³)`. -/
private lemma combine_third_order_asymptotics {τ₀ a₀ H₀ q₀ j₀ cVal C_K : ℝ}
    {u zR sK : ℝ → ℝ} (hu_tendsto : Tendsto u (𝓝 τ₀) (𝓝 0))
    (hzR_cont : ContinuousAt zR τ₀)
    (hzR_taylor : (fun τ => zR τ -
      (u τ + (1 + q₀ / 2) * u τ ^ 2 + (1 + q₀ + j₀ / 6) * u τ ^ 3)) =o[𝓝 τ₀]
      (fun τ => u τ ^ 3))
    (hSK_u : (fun τ => a₀ * sK τ -
      cVal / H₀ * (u τ + u τ ^ 2 / 2 + ((2 + q₀ - C_K) / 6) * u τ ^ 3)) =o[𝓝 τ₀]
      (fun τ => u τ ^ 3)) :
    (fun τ => (1 + zR τ) * a₀ * sK τ -
      cVal / H₀ * (zR τ + (1 - q₀) / 2 * zR τ ^ 2 -
        (1 - q₀ - 3 * q₀ ^ 2 + j₀ + C_K) / 6 * zR τ ^ 3)) =o[𝓝 τ₀]
      (fun τ => zR τ ^ 3) := by
  let Pz : ℝ → ℝ := fun τ => u τ + (1 + q₀ / 2) * u τ ^ 2 + (1 + q₀ + j₀ / 6) * u τ ^ 3
  let PSK : ℝ → ℝ := fun τ =>
    cVal / H₀ * (u τ + u τ ^ 2 / 2 + ((2 + q₀ - C_K) / 6) * u τ ^ 3)
  let PdL : ℝ → ℝ := fun τ =>
    cVal / H₀ * (u τ + 3 / 2 * u τ ^ 2 + ((11 + 4 * q₀ - C_K) / 6) * u τ ^ 3)
  let C3 : ℝ := (1 - q₀ - 3 * q₀ ^ 2 + j₀ + C_K) / 6
  have hu_bigO_one : u =O[𝓝 τ₀] (fun _ => (1 : ℝ)) := hu_tendsto.isBigO_one ℝ
  have hPz_bigO_one : Pz =O[𝓝 τ₀] (fun _ => (1 : ℝ)) := by
    have h1 := hu_bigO_one
    have h2 := (hu_bigO_one.pow 2).const_mul_left (1 + q₀ / 2)
    have h3 := (hu_bigO_one.pow 3).const_mul_left (1 + q₀ + j₀ / 6)
    exact ((h1.add (by simpa using h2)).add (by simpa using h3))
  have hPSK_bigO_one : PSK =O[𝓝 τ₀] (fun _ => (1 : ℝ)) := by
    have h1 := hu_bigO_one
    have h2 : (fun τ => u τ ^ 2 / 2) =O[𝓝 τ₀] (fun _ => (1 : ℝ)) :=
      ((hu_bigO_one.pow 2).const_mul_left (1 / 2 : ℝ)).congr'
        (Eventually.of_forall fun τ => by ring) (Eventually.of_forall fun _ => by ring)
    have h3 : (fun τ => ((2 + q₀ - C_K) / 6) * u τ ^ 3) =O[𝓝 τ₀] (fun _ => (1 : ℝ)) :=
      ((hu_bigO_one.pow 3).const_mul_left ((2 + q₀ - C_K) / 6)).congr'
        (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => by ring)
    exact ((h1.add h2).add h3).const_mul_left (cVal / H₀)
  -- Step 1: `(1 + zR) * a₀ * sK = PdL + o(u^3)`.
  have hdL_u : (fun τ => (1 + zR τ) * a₀ * sK τ - PdL τ) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
    have h1z_bigO : (fun τ => 1 + zR τ) =O[𝓝 τ₀] (fun _ => (1 : ℝ)) :=
      (continuousAt_const.add hzR_cont).isBigO_one ℝ
    have ht1 : (fun τ => (1 + zR τ) * (a₀ * sK τ - PSK τ)) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      simpa using h1z_bigO.mul_isLittleO hSK_u
    have ht2 : (fun τ => (zR τ - Pz τ) * PSK τ) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      simpa using hzR_taylor.mul_isBigO hPSK_bigO_one
    have ht3 : (fun τ => (1 + Pz τ) * PSK τ - PdL τ) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      have hpoly : ∀ τ, (1 + Pz τ) * PSK τ - PdL τ =
          cVal / H₀ *
            (((1 + q₀ + j₀ / 6 + (1 + q₀ / 2) / 2 + (2 + q₀ - C_K) / 6) * u τ ^ 4) +
            (((1 + q₀ + j₀ / 6) / 2 + (1 + q₀ / 2) * ((2 + q₀ - C_K) / 6)) * u τ ^ 5) +
            ((1 + q₀ + j₀ / 6) * ((2 + q₀ - C_K) / 6) * u τ ^ 6)) := by
        intro τ; dsimp only [Pz, PSK, PdL]; ring
      have h4 := (isLittleO_pow_succ_of_le hu_tendsto 4 (by omega)).const_mul_left
        (1 + q₀ + j₀ / 6 + (1 + q₀ / 2) / 2 + (2 + q₀ - C_K) / 6)
      have h5 := (isLittleO_pow_succ_of_le hu_tendsto 5 (by omega)).const_mul_left
        ((1 + q₀ + j₀ / 6) / 2 + (1 + q₀ / 2) * ((2 + q₀ - C_K) / 6))
      have h6 := (isLittleO_pow_succ_of_le hu_tendsto 6 (by omega)).const_mul_left
        ((1 + q₀ + j₀ / 6) * ((2 + q₀ - C_K) / 6))
      exact (((h4.add h5).add h6).const_mul_left (cVal / H₀)).congr'
        (Eventually.of_forall fun τ => (hpoly τ).symm) (Eventually.of_forall fun _ => rfl)
    refine ((ht1.add ht2).add ht3).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun _ => rfl)
  -- Step 2: `zR - u = o(u)`, `zR = O(u)`, and `u = O(zR)`.
  have hz_lin : (fun τ => zR τ - u τ) =o[𝓝 τ₀] u := by
    have h1 : (fun τ => zR τ - Pz τ) =o[𝓝 τ₀] u :=
      hzR_taylor.trans_isBigO (isBigO_pow_three_one hu_tendsto)
    have h2 : (fun τ => Pz τ - u τ) =o[𝓝 τ₀] u := by
      have h0 : Tendsto (fun τ =>
          (1 + q₀ / 2) * u τ + (1 + q₀ + j₀ / 6) * u τ ^ 2) (𝓝 τ₀) (𝓝 0) := by
        simpa using (hu_tendsto.const_mul (1 + q₀ / 2)).add
          ((hu_tendsto.pow 2).const_mul (1 + q₀ + j₀ / 6))
      have hmul := (isLittleO_one_iff ℝ |>.mpr h0).mul_isBigO (isBigO_refl u (𝓝 τ₀))
      exact hmul.congr' (Eventually.of_forall fun τ => by dsimp only [Pz]; ring)
        (Eventually.of_forall fun τ => one_mul _)
    exact (h1.add h2).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun _ => rfl)
  have hzR_bigO : zR =O[𝓝 τ₀] u :=
    (hz_lin.isBigO.add (isBigO_refl u (𝓝 τ₀))).congr'
      (Eventually.of_forall fun τ => by ring) (Eventually.of_forall fun _ => rfl)
  have hu_bigO_zR : u =O[𝓝 τ₀] zR := by
    rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hz_lin.bound (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
    have htri := norm_sub_norm_le (u τ) (zR τ)
    rw [norm_sub_rev] at htri
    linarith
  -- Step 3: `zR² = u² + (2 + q₀) u³ + o(u³)` and `zR³ = u³ + o(u³)`.
  have hzR_sq : (fun τ => zR τ ^ 2 - (u τ ^ 2 + (2 + q₀) * u τ ^ 3)) =o[𝓝 τ₀]
      (fun τ => u τ ^ 3) := by
    have h1 : (fun τ => (zR τ - Pz τ) * (zR τ + Pz τ)) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      simpa using hzR_taylor.mul_isBigO ((hzR_cont.isBigO_one ℝ).add hPz_bigO_one)
    have h2 : (fun τ => Pz τ ^ 2 - (u τ ^ 2 + (2 + q₀) * u τ ^ 3)) =o[𝓝 τ₀]
        (fun τ => u τ ^ 3) := by
      have hpoly : ∀ τ, Pz τ ^ 2 - (u τ ^ 2 + (2 + q₀) * u τ ^ 3) =
          (((1 + q₀ / 2) ^ 2 + 2 * (1 + q₀ + j₀ / 6)) * u τ ^ 4) +
          ((2 * (1 + q₀ / 2) * (1 + q₀ + j₀ / 6)) * u τ ^ 5) +
          (((1 + q₀ + j₀ / 6) ^ 2) * u τ ^ 6) := by
        intro τ; dsimp only [Pz]; ring
      have h4 := (isLittleO_pow_succ_of_le hu_tendsto 4 (by omega)).const_mul_left
        ((1 + q₀ / 2) ^ 2 + 2 * (1 + q₀ + j₀ / 6))
      have h5 := (isLittleO_pow_succ_of_le hu_tendsto 5 (by omega)).const_mul_left
        (2 * (1 + q₀ / 2) * (1 + q₀ + j₀ / 6))
      have h6 := (isLittleO_pow_succ_of_le hu_tendsto 6 (by omega)).const_mul_left
        ((1 + q₀ + j₀ / 6) ^ 2)
      exact ((h4.add h5).add h6).congr' (Eventually.of_forall fun τ => (hpoly τ).symm)
        (Eventually.of_forall fun _ => rfl)
    exact (h1.add h2).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun _ => rfl)
  have hzR_cube : (fun τ => zR τ ^ 3 - u τ ^ 3) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
    have hfac_bigO : (fun τ => zR τ ^ 2 + zR τ * u τ + u τ ^ 2) =O[𝓝 τ₀]
        (fun τ => u τ ^ 2) := by
      have ha := hzR_bigO.pow 2
      have hb : (fun τ => zR τ * u τ) =O[𝓝 τ₀] (fun τ => u τ ^ 2) := by
        simpa [sq] using hzR_bigO.mul (isBigO_refl u (𝓝 τ₀))
      exact (ha.add hb).add (isBigO_refl _ _)
    exact (hz_lin.mul_isBigO hfac_bigO).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun τ => by ring)
  -- Step 4: Target polynomial in `zR` equals `PdL + o(u^3)`.
  have htarget_u : (fun τ => cVal / H₀ * (zR τ + (1 - q₀) / 2 * zR τ ^ 2 - C3 * zR τ ^ 3) -
      PdL τ) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
    have h2 := hzR_sq.const_mul_left ((1 - q₀) / 2)
    have h3 := hzR_cube.const_mul_left (-C3)
    have hcomb := ((hzR_taylor.add h2).add h3).const_mul_left (cVal / H₀)
    refine hcomb.congr' (Eventually.of_forall fun τ => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [Pz, PdL, C3]
    ring
  have hdiff : (fun τ => (1 + zR τ) * a₀ * sK τ -
      cVal / H₀ * (zR τ + (1 - q₀) / 2 * zR τ ^ 2 - C3 * zR τ ^ 3)) =o[𝓝 τ₀]
      (fun τ => u τ ^ 3) :=
    (hdL_u.sub htarget_u).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun _ => rfl)
  exact hdiff.trans_isBigO (hu_bigO_zR.pow 3)

end Helpers

/-- Let `U` be a Friedmann–Lemaître–Robertson–Walker model (`Cosmology.FLRW`): a scale factor
`a = U.a`, positive on an open interval `U.I` of cosmic time, with spatial geometry `U.geometry`
of curvature constant `K = U.geometry.curvature`, so that the metric is
`-c² dt² + a(t)² (dχ² + S_K(χ)² dΩ²)` with transverse comoving distance
`S_K = U.transverseComovingDistance`, equal to `sin (√K * χ) / √K`, `χ` or
`sinh (√(-K) * χ) / √(-K)` according as `K > 0`, `K = 0` or `K < 0`; every `K : ℝ` is the curvature
of some spatial geometry. Let `c` be the (positive) speed of light, let `t₀ ∈ U.I`, let `a` be of
class `C³` on `U.I`, and let the Hubble constant `H₀ = ∂ₜ a t₀ / a t₀` be positive. Put
`q₀ = -(∂ₜ (∂ₜ a) t₀ * a t₀) / (∂ₜ a t₀) ^ 2` (the deceleration parameter) and
`j₀ = ∂ₜ (∂ₜ (∂ₜ a)) t₀ * a t₀ ^ 2 / (∂ₜ a t₀) ^ 3` (the jerk parameter). For an emission time
`tₑ`, the comoving distance of a radial light ray is `χ tₑ = c * ∫ t in tₑ..t₀, 1 / a t`
(`U.comovingDistance c tₑ t₀`), its redshift `z tₑ` satisfies `1 + z tₑ = a t₀ / a tₑ`
(`U.redshift t₀ tₑ`), and the luminosity distance is `d_L tₑ = (1 + z tₑ) * a t₀ * S_K (χ tₑ)`.
Then

* `z tₑ → 0⁺` as `tₑ → t₀⁻`;
* `z` is strictly decreasing on some interval `(t₁, t₀]` with `t₁ < t₀`;
* `d_L = (c / H₀) * (z + (1 - q₀) / 2 * z ^ 2) + O(z ^ 3)` as `tₑ → t₀⁻`;
* refining this, as `tₑ → t₀⁻`,
  `d_L = (c / H₀) * (z + (1 - q₀) / 2 * z ^ 2
    - (1 - q₀ - 3 * q₀ ^ 2 + j₀ + K * c ^ 2 / (H₀ ^ 2 * a t₀ ^ 2)) / 6 * z ^ 3) + o(z ^ 3)`.

So spatial curvature first enters at order `z ^ 3`, whose coefficient depends on `j₀` and on
`K * c ^ 2 / (H₀ ^ 2 * a t₀ ^ 2)`. Since `z` is continuous and strictly decreasing on `(t₁, t₀]`
with `z t₀ = 0`, it maps a left neighbourhood of `t₀` homeomorphically onto a right neighbourhood
of `0`, so the relations along `tₑ → t₀⁻` are the same relations in terms of `z` as `z → 0⁺`. The
explicit `z ^ 3` coefficient is the source's third-order term; `C³` regularity of `a` makes it
valid with an `o(z ^ 3)` remainder.

Source: M. Visser, *Jerk, snap and the cosmological equation of state*, Classical and Quantum
Gravity 21 (2004), 2603–2616, [arXiv:gr-qc/0309109v4](https://arxiv.org/abs/gr-qc/0309109v4),
Section 4, Eqs. (31)–(46). -/
public theorem luminosity_distance_second_order (U : FLRW) (c : SpeedOfLight) {t₀ : Time}
    (ht₀ : t₀ ∈ U.I) (ha : ContDiffOn ℝ 3 U.a U.I) (hH₀ : 0 < hubbleConstant U.a t₀) :
    let H₀ : ℝ := hubbleConstant U.a t₀
    let q₀ : ℝ := decelerationParameter U.a t₀
    let j₀ : ℝ := ∂ₜ (∂ₜ (∂ₜ U.a)) t₀ * U.a t₀ ^ 2 / (∂ₜ U.a t₀) ^ 3
    let K : ℝ := U.geometry.curvature
    let z : Time → ℝ := U.redshift t₀
    let dL : Time → ℝ := fun tₑ =>
      (1 + z tₑ) * U.a t₀ * U.transverseComovingDistance (U.comovingDistance c tₑ t₀)
    Tendsto z (𝓝[<] t₀) (𝓝[>] 0) ∧
      (∃ t₁ < t₀, StrictAntiOn z (Ioc t₁ t₀)) ∧
      (fun tₑ => dL tₑ - (c : ℝ) / H₀ * (z tₑ + (1 - q₀) / 2 * z tₑ ^ 2)) =O[𝓝[<] t₀]
        (fun tₑ => z tₑ ^ 3) ∧
      (fun tₑ => dL tₑ - (c : ℝ) / H₀ * (z tₑ + (1 - q₀) / 2 * z tₑ ^ 2 -
          (1 - q₀ - 3 * q₀ ^ 2 + j₀ + K * (c : ℝ) ^ 2 / (H₀ ^ 2 * U.a t₀ ^ 2)) / 6 * z tₑ ^ 3))
        =o[𝓝[<] t₀] (fun tₑ => z tₑ ^ 3) := by
  intro H₀ q₀ j₀ K z dL
  set τ₀ : ℝ := t₀.val
  set S : Set ℝ := {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I}
  have hS_open : IsOpen S := U.isOpen_I.preimage toRealCLE.symm.continuous
  have hτ₀_S : τ₀ ∈ S := ht₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS_open τ₀ hτ₀_S
  set s : Set ℝ := Ioo (τ₀ - δ) (τ₀ + δ)
  have hs_open : IsOpen s := isOpen_Ioo
  have hs_conv : Convex ℝ s := convex_Ioo _ _
  have hτ₀_s : τ₀ ∈ s := ⟨by linarith, by linarith⟩
  have hs_sub : s ⊆ S := fun τ hτ => hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  let aR : ℝ → ℝ := fun τ => U.a ⟨τ⟩
  let zR : ℝ → ℝ := fun τ => z ⟨τ⟩
  let χR : ℝ → ℝ := fun τ => U.comovingDistance c ⟨τ⟩ t₀
  have haR_cd : ContDiffOn ℝ 3 aR s :=
    ha.comp toRealCLE.symm.contDiff.contDiffOn (fun _ h => hs_sub h)
  have ha₀_pos : 0 < aR τ₀ := U.a_pos t₀ ht₀
  have ha₀_ne : aR τ₀ ≠ 0 := ha₀_pos.ne'
  have hH₀_ne : H₀ ≠ 0 := hH₀.ne'
  have ha1_eq : deriv aR τ₀ = aR τ₀ * H₀ := by
    rw [← time_deriv_eq_deriv_comp U.a τ₀]
    exact U.deriv_scaleFactor_eq_mul_hubbleConstant ht₀
  have ha2_eq : deriv (deriv aR) τ₀ = -q₀ * H₀ ^ 2 * aR τ₀ := by
    have hfun : deriv aR = fun τ => ∂ₜ U.a ⟨τ⟩ :=
      funext fun τ => (time_deriv_eq_deriv_comp U.a τ).symm
    have h2 : deriv (deriv aR) τ₀ = ∂ₜ (∂ₜ U.a) t₀ := by
      rw [hfun, ← time_deriv_eq_deriv_comp (∂ₜ U.a) τ₀]
    rw [h2]
    have hq : q₀ = -(∂ₜ (∂ₜ U.a) t₀ * U.a t₀) / (∂ₜ U.a t₀) ^ 2 := rfl
    have hd1 : ∂ₜ U.a t₀ = aR τ₀ * H₀ := U.deriv_scaleFactor_eq_mul_hubbleConstant ht₀
    rw [hq, hd1]
    field_simp [ha₀_ne, hH₀_ne]
    ring
  have ha3_eq : deriv (deriv (deriv aR)) τ₀ = j₀ * H₀ ^ 3 * aR τ₀ := by
    have hfun1 : deriv aR = fun τ => ∂ₜ U.a ⟨τ⟩ :=
      funext fun τ => (time_deriv_eq_deriv_comp U.a τ).symm
    have hfun2 : deriv (deriv aR) = fun τ => ∂ₜ (∂ₜ U.a) ⟨τ⟩ := by
      ext τ; rw [hfun1, ← time_deriv_eq_deriv_comp (∂ₜ U.a) τ]
    have h3 : deriv (deriv (deriv aR)) τ₀ = ∂ₜ (∂ₜ (∂ₜ U.a)) t₀ := by
      rw [hfun2, ← time_deriv_eq_deriv_comp (∂ₜ (∂ₜ U.a)) τ₀]
    rw [h3]
    have hj : j₀ = ∂ₜ (∂ₜ (∂ₜ U.a)) t₀ * U.a t₀ ^ 2 / (∂ₜ U.a t₀) ^ 3 := rfl
    have hd1 : ∂ₜ U.a t₀ = aR τ₀ * H₀ := U.deriv_scaleFactor_eq_mul_hubbleConstant ht₀
    rw [hj, hd1]
    change ∂ₜ (∂ₜ (∂ₜ U.a)) t₀ =
      ∂ₜ (∂ₜ (∂ₜ U.a)) t₀ * aR τ₀ ^ 2 / (aR τ₀ * H₀) ^ 3 * H₀ ^ 3 * aR τ₀
    field_simp [ha₀_ne, hH₀_ne]
  -- 1 & 2: Strict monotonicity of `z` on `(t₁, t₀]` and `z → 0⁺` as `tₑ → t₀⁻`.
  have hzR_cd : ContDiffOn ℝ 3 zR s := by
    have hdiv : ContDiffOn ℝ 3 (fun τ => aR τ₀ / aR τ) s :=
      contDiffOn_const.div haR_cd (fun τ hτ => U.a_ne_zero (hs_sub hτ))
    exact hdiv.sub contDiffOn_const
  have hzR_deriv_cont : ContinuousOn (deriv zR) s := by
    have h1 : ContDiffOn ℝ 2 (derivWithin zR s) s :=
      hzR_cd.derivWithin hs_open.uniqueDiffOn (by norm_num)
    exact h1.continuousOn.congr fun τ hτ => (derivWithin_of_isOpen hs_open hτ).symm
  have hz0 : U.redshift t₀ t₀ = 0 := by
    simp only [FLRW.redshift, div_self (U.a_ne_zero ht₀), sub_self]
  have hzR_deriv_neg0 : deriv zR τ₀ < 0 := by
    rw [← time_deriv_eq_deriv_comp z τ₀, U.deriv_redshift ht₀, hz0]
    linarith
  have hnhds_neg : ∀ᶠ τ in 𝓝 τ₀, deriv zR τ < 0 ∧ τ ∈ s := by
    have hcont : ContinuousAt (deriv zR) τ₀ :=
      hzR_deriv_cont.continuousAt (hs_open.mem_nhds hτ₀_s)
    exact (hcont.eventually (Iio_mem_nhds hzR_deriv_neg0)).and (hs_open.mem_nhds hτ₀_s)
  obtain ⟨η, hη_pos, hη_prop⟩ := Metric.eventually_nhds_iff.mp hnhds_neg
  let t₁ : Time := ⟨τ₀ - η⟩
  have ht₁_lt : t₁ < t₀ := (Time.lt_def t₁ t₀).mpr (by dsimp only [t₁]; linarith)
  have hIoc_sub : Ioc (τ₀ - η) τ₀ ⊆ s := by
    intro τ hτ
    have hdist : dist τ τ₀ < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact (hη_prop hdist).2
  have hzR_strictAnti : StrictAntiOn zR (Ioc (τ₀ - η) τ₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact hzR_cd.continuousOn.mono hIoc_sub
    · intro τ hτ
      rw [interior_Ioc] at hτ
      have hdist : dist τ τ₀ < η := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact (hη_prop hdist).1
  have hz_strictAnti : StrictAntiOn z (Ioc t₁ t₀) := by
    intro x hx y hy hxy
    have hx' : x.val ∈ Ioc (τ₀ - η) τ₀ := ⟨(Time.lt_def _ _).mp hx.1, (Time.le_def _ _).mp hx.2⟩
    have hy' : y.val ∈ Ioc (τ₀ - η) τ₀ := ⟨(Time.lt_def _ _).mp hy.1, (Time.le_def _ _).mp hy.2⟩
    exact hzR_strictAnti hx' hy' ((Time.lt_def _ _).mp hxy)
  have hz_tendsto : Tendsto z (𝓝[<] t₀) (𝓝[>] 0) := by
    have hz_cont : ContinuousAt z t₀ := by
      have h1 : ContinuousAt zR τ₀ := hzR_cd.continuousOn.continuousAt (hs_open.mem_nhds hτ₀_s)
      exact h1.comp toRealCLE.continuous.continuousAt
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hz0]
      exact hz_cont.tendsto.mono_left nhdsWithin_le_nhds
    · have hopen_gt : IsOpen {t : Time | t₁ < t} := by
        have h1 : {t : Time | t₁ < t} = toRealCLE ⁻¹' Ioi (τ₀ - η) := by
          ext t; exact Time.lt_def t₁ t
        rw [h1]
        exact isOpen_Ioi.preimage toRealCLE.continuous
      have hmem_gt : {t : Time | t₁ < t} ∈ 𝓝[<] t₀ :=
        nhdsWithin_le_nhds (hopen_gt.mem_nhds ht₁_lt)
      filter_upwards [hmem_gt, self_mem_nhdsWithin] with t ht_gt ht_lt
      change 0 < z t
      rw [← hz0]
      exact hz_strictAnti ⟨ht_gt, ht_lt.le⟩ ⟨ht₁_lt, le_rfl⟩ ht_lt
  -- 3rd-order Taylor expansions of `aR`, `zR`, `χR`, and `S_K(χR)` in `u(τ) = H₀ * (τ₀ - τ)`.
  let u : ℝ → ℝ := fun τ => H₀ * (τ₀ - τ)
  have hu_tendsto : Tendsto u (𝓝 τ₀) (𝓝 0) := by
    have h : Continuous u := continuous_const.mul (continuous_const.sub continuous_id)
    simpa [u] using h.tendsto τ₀
  have haR_taylor : (fun τ => aR τ - aR τ₀ * (1 - u τ - q₀ / 2 * u τ ^ 2 - j₀ / 6 * u τ ^ 3))
      =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
    have htay := taylor_isLittleO hs_conv hτ₀_s haR_cd
    rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds hτ₀_s)] at htay
    have hbig : (fun τ => (τ - τ₀) ^ 3) =O[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      have heq : (fun τ => (τ - τ₀) ^ 3) = fun τ => (-1 / H₀ ^ 3) * u τ ^ 3 := by
        ext τ; dsimp only [u]; field_simp [hH₀_ne]; ring
      rw [heq]
      exact (isBigO_refl _ _).const_mul_left _
    refine (htay.trans_isBigO hbig).congr' (Eventually.of_forall fun τ => ?_)
      (Eventually.of_forall fun _ => rfl)
    dsimp only
    rw [taylorWithinEval_three hs_open hτ₀_s τ, ha1_eq, ha2_eq, ha3_eq]
    dsimp only [u]
    ring
  let Pz : ℝ → ℝ := fun τ => u τ + (1 + q₀ / 2) * u τ ^ 2 + (1 + q₀ + j₀ / 6) * u τ ^ 3
  have hzR_taylor : (fun τ => zR τ - Pz τ) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
    let Pa : ℝ → ℝ := fun τ => 1 - u τ - q₀ / 2 * u τ ^ 2 - j₀ / 6 * u τ ^ 3
    have hprod_rem : (fun τ => aR τ₀ * (1 - Pa τ * (1 + Pz τ))) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      have hpoly : ∀ τ, aR τ₀ * (1 - Pa τ * (1 + Pz τ)) =
          aR τ₀ * (((1 + 3 / 2 * q₀ + q₀ ^ 2 / 4 + j₀ / 3) * u τ ^ 4) +
            ((q₀ / 2 * (1 + q₀ + j₀ / 6) + j₀ / 6 * (1 + q₀ / 2)) * u τ ^ 5) +
            ((j₀ / 6 * (1 + q₀ + j₀ / 6)) * u τ ^ 6)) := by
        intro τ; dsimp only [Pa, Pz]; ring
      have h4 := (isLittleO_pow_succ_of_le hu_tendsto 4 (by omega)).const_mul_left
        (1 + 3 / 2 * q₀ + q₀ ^ 2 / 4 + j₀ / 3)
      have h5 := (isLittleO_pow_succ_of_le hu_tendsto 5 (by omega)).const_mul_left
        (q₀ / 2 * (1 + q₀ + j₀ / 6) + j₀ / 6 * (1 + q₀ / 2))
      have h6 := (isLittleO_pow_succ_of_le hu_tendsto 6 (by omega)).const_mul_left
        (j₀ / 6 * (1 + q₀ + j₀ / 6))
      exact (((h4.add h5).add h6).const_mul_left (aR τ₀)).congr'
        (Eventually.of_forall fun τ => (hpoly τ).symm) (Eventually.of_forall fun _ => rfl)
    have hPz_bigO : (fun τ => 1 + Pz τ) =O[𝓝 τ₀] (fun _ => (1 : ℝ)) := by
      have hcont : Continuous (fun τ => 1 + Pz τ) := by dsimp only [Pz, u]; fun_prop
      exact hcont.continuousAt.isBigO_one ℝ
    have hnum : (fun τ => aR τ₀ - aR τ * (1 + Pz τ)) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      have h1 : (fun τ => (aR τ - aR τ₀ * Pa τ) * (1 + Pz τ)) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
        simpa using haR_taylor.mul_isBigO hPz_bigO
      exact (hprod_rem.sub h1).congr' (Eventually.of_forall fun τ => by ring)
        (Eventually.of_forall fun _ => rfl)
    have hinv_bigO : (fun τ => (aR τ)⁻¹) =O[𝓝 τ₀] (fun _ => (1 : ℝ)) :=
      ((haR_cd.continuousOn.continuousAt (hs_open.mem_nhds hτ₀_s)).inv₀ ha₀_ne).isBigO_one ℝ
    have hdiv : (fun τ => (aR τ₀ - aR τ * (1 + Pz τ)) * (aR τ)⁻¹) =o[𝓝 τ₀]
        (fun τ => u τ ^ 3) := by
      simpa using hnum.mul_isBigO hinv_bigO
    refine hdiv.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hs_open.mem_nhds hτ₀_s] with τ hτ
    have ha_ne : aR τ ≠ 0 := U.a_ne_zero (hs_sub hτ)
    change (aR τ₀ - aR τ * (1 + Pz τ)) * (aR τ)⁻¹ = aR τ₀ / aR τ - 1 - Pz τ
    field_simp [ha_ne]
    ring
  have hχR_deriv : ∀ τ ∈ s, deriv χR τ = -(c : ℝ) / aR τ := by
    intro τ hτ
    rw [← time_deriv_eq_deriv_comp (fun t => U.comovingDistance c t t₀) τ]
    exact U.deriv_comovingDistance ht₀ (hs_sub hτ)
  have hχR_diff : DifferentiableOn ℝ χR s := by
    intro τ hτ
    have hf : ContinuousOn (fun σ : ℝ => 1 / aR σ) s :=
      continuousOn_const.div haR_cd.continuousOn (fun σ hσ => U.a_ne_zero (hs_sub hσ))
    have hsub : uIcc τ τ₀ ⊆ s := hs_conv.ordConnected.uIcc_subset hτ hτ₀_s
    have hint : HasDerivAt (fun σ : ℝ => ∫ x in σ..τ₀, 1 / aR x) (-(1 / aR τ)) τ :=
      intervalIntegral.integral_hasDerivAt_left ((hf.mono hsub).intervalIntegrable)
        (hf.stronglyMeasurableAtFilter hs_open τ hτ) (hf.continuousAt (hs_open.mem_nhds hτ))
    exact (hint.const_mul (c : ℝ)).differentiableAt.differentiableWithinAt
  have hχR_cd : ContDiffOn ℝ 3 χR s := by
    change ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) χR s
    rw [contDiffOn_succ_iff_derivWithin hs_open.uniqueDiffOn]
    refine ⟨hχR_diff, by simp, ?_⟩
    have hcd_rhs : ContDiffOn ℝ 2 (fun τ => -(c : ℝ) / aR τ) s :=
      contDiffOn_const.div (haR_cd.of_le (by norm_num)) (fun τ hτ => U.a_ne_zero (hs_sub hτ))
    exact hcd_rhs.congr fun τ hτ => by rw [derivWithin_of_isOpen hs_open hτ, hχR_deriv τ hτ]
  have hχR_0 : χR τ₀ = 0 := by simp [χR, FLRW.comovingDistance, τ₀]
  have hχR_1 : deriv χR τ₀ = -(c : ℝ) / aR τ₀ := hχR_deriv τ₀ hτ₀_s
  have hχR_2 : deriv (deriv χR) τ₀ = (c : ℝ) * H₀ / aR τ₀ := by
    have hev : deriv χR =ᶠ[𝓝 τ₀] fun τ => -(c : ℝ) / aR τ := by
      filter_upwards [hs_open.mem_nhds hτ₀_s] with τ hτ using hχR_deriv τ hτ
    rw [hev.deriv_eq]
    have ha_d : HasDerivAt aR (deriv aR τ₀) τ₀ :=
      ((haR_cd.differentiableOn (by norm_num) _ hτ₀_s).differentiableAt
        (hs_open.mem_nhds hτ₀_s)).hasDerivAt
    have hd := (hasDerivAt_const τ₀ (-(c : ℝ))).fun_div ha_d ha₀_ne
    rw [hd.deriv, ha1_eq]
    field_simp [ha₀_ne]
    ring
  have hχR_3 : deriv (deriv (deriv χR)) τ₀ = -(c : ℝ) * (2 + q₀) * H₀ ^ 2 / aR τ₀ := by
    have hev1 : deriv (deriv χR) =ᶠ[𝓝 τ₀] fun τ => (c : ℝ) * deriv aR τ / aR τ ^ 2 := by
      filter_upwards [hs_open.mem_nhds hτ₀_s] with τ hτ
      have hev_τ : deriv χR =ᶠ[𝓝 τ] fun σ => -(c : ℝ) / aR σ := by
        filter_upwards [hs_open.mem_nhds hτ] with σ hσ using hχR_deriv σ hσ
      rw [hev_τ.deriv_eq]
      have ha_d : HasDerivAt aR (deriv aR τ) τ :=
        ((haR_cd.differentiableOn (by norm_num) _ hτ).differentiableAt
          (hs_open.mem_nhds hτ)).hasDerivAt
      have hd := (hasDerivAt_const τ (-(c : ℝ))).fun_div ha_d (U.a_ne_zero (hs_sub hτ))
      rw [hd.deriv]
      ring
    rw [hev1.deriv_eq]
    have ha_d : HasDerivAt aR (deriv aR τ₀) τ₀ :=
      ((haR_cd.differentiableOn (by norm_num) _ hτ₀_s).differentiableAt
        (hs_open.mem_nhds hτ₀_s)).hasDerivAt
    have ha2_d : HasDerivAt (deriv aR) (deriv (deriv aR) τ₀) τ₀ := by
      have hcd1 : ContDiffOn ℝ 2 (derivWithin aR s) s :=
        haR_cd.derivWithin hs_open.uniqueDiffOn (by norm_num)
      have hev_a : deriv aR =ᶠ[𝓝 τ₀] derivWithin aR s := by
        filter_upwards [hs_open.mem_nhds hτ₀_s] with τ hτ using
          (derivWithin_of_isOpen hs_open hτ).symm
      have hd1 := ((hcd1.differentiableOn (by norm_num) _ hτ₀_s).differentiableAt
        (hs_open.mem_nhds hτ₀_s)).hasDerivAt.congr_of_eventuallyEq hev_a
      exact hd1.congr_deriv (by rw [hd1.deriv])
    have hd := (ha2_d.const_mul (c : ℝ)).fun_div (ha_d.fun_pow 2) (pow_ne_zero 2 ha₀_ne)
    rw [hd.deriv, ha1_eq, ha2_eq]
    field_simp [ha₀_ne]
    ring
  let Pχ : ℝ → ℝ := fun τ => (c : ℝ) / (aR τ₀ * H₀) *
    (u τ + u τ ^ 2 / 2 + (2 + q₀) / 6 * u τ ^ 3)
  have hχR_taylor : (fun τ => χR τ - Pχ τ) =o[𝓝 τ₀] (fun τ => u τ ^ 3) := by
    have htay := taylor_isLittleO hs_conv hτ₀_s hχR_cd
    rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds hτ₀_s)] at htay
    have hbig : (fun τ => (τ - τ₀) ^ 3) =O[𝓝 τ₀] (fun τ => u τ ^ 3) := by
      have heq : (fun τ => (τ - τ₀) ^ 3) = fun τ => (-1 / H₀ ^ 3) * u τ ^ 3 := by
        ext τ; dsimp only [u]; field_simp [hH₀_ne]; ring
      rw [heq]
      exact (isBigO_refl _ _).const_mul_left _
    refine (htay.trans_isBigO hbig).congr' (Eventually.of_forall fun τ => ?_)
      (Eventually.of_forall fun _ => rfl)
    dsimp only
    rw [taylorWithinEval_three hs_open hτ₀_s τ, hχR_0, hχR_1, hχR_2, hχR_3]
    dsimp only [Pχ, u]
    field_simp [ha₀_ne, hH₀_ne]
    ring
  have hχR_tendsto : Tendsto χR (𝓝 τ₀) (𝓝 0) := by
    simpa [hχR_0] using (hχR_cd.continuousOn.continuousAt (hs_open.mem_nhds hτ₀_s)).tendsto
  have hχ_lin : (fun τ => χR τ - (c : ℝ) / (aR τ₀ * H₀) * u τ) =o[𝓝 τ₀] u := by
    have h1 : (fun τ => χR τ - Pχ τ) =o[𝓝 τ₀] u :=
      hχR_taylor.trans_isBigO (isBigO_pow_three_one hu_tendsto)
    have h2 : (fun τ => Pχ τ - (c : ℝ) / (aR τ₀ * H₀) * u τ) =o[𝓝 τ₀] u := by
      have h0 : Tendsto (fun τ =>
          (c : ℝ) / (aR τ₀ * H₀) * (u τ / 2 + (2 + q₀) / 6 * u τ ^ 2)) (𝓝 τ₀) (𝓝 0) := by
        simpa using ((hu_tendsto.div_const 2).add
          ((hu_tendsto.pow 2).const_mul ((2 + q₀) / 6))).const_mul ((c : ℝ) / (aR τ₀ * H₀))
      have hmul := (isLittleO_one_iff ℝ |>.mpr h0).mul_isBigO (isBigO_refl u (𝓝 τ₀))
      exact hmul.congr' (Eventually.of_forall fun τ => by dsimp only [Pχ]; ring)
        (Eventually.of_forall fun τ => one_mul _)
    exact (h1.add h2).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun _ => rfl)
  have hχR_bigO : χR =O[𝓝 τ₀] u :=
    (hχ_lin.isBigO.add ((isBigO_refl u (𝓝 τ₀)).const_mul_left ((c : ℝ) / (aR τ₀ * H₀)))).congr'
      (Eventually.of_forall fun τ => by ring) (Eventually.of_forall fun _ => rfl)
  have hSK_comp : (fun τ => U.transverseComovingDistance (χR τ) -
      (χR τ - K / 6 * χR τ ^ 3)) =o[𝓝 τ₀] (fun τ => u τ ^ 3) :=
    ((transverseComovingDistance_taylor_third U).comp_tendsto hχR_tendsto).trans_isBigO
      (hχR_bigO.pow 3)
  have hχR_cube : (fun τ => χR τ ^ 3 - ((c : ℝ) / (aR τ₀ * H₀)) ^ 3 * u τ ^ 3) =o[𝓝 τ₀]
      (fun τ => u τ ^ 3) := by
    have hlin_bigO : (fun τ => (c : ℝ) / (aR τ₀ * H₀) * u τ) =O[𝓝 τ₀] u :=
      (isBigO_refl u (𝓝 τ₀)).const_mul_left _
    have hfac_bigO : (fun τ => χR τ ^ 2 + χR τ * ((c : ℝ) / (aR τ₀ * H₀) * u τ) +
        ((c : ℝ) / (aR τ₀ * H₀) * u τ) ^ 2) =O[𝓝 τ₀] (fun τ => u τ ^ 2) := by
      have ha := hχR_bigO.pow 2
      have hb : (fun τ => χR τ * ((c : ℝ) / (aR τ₀ * H₀) * u τ)) =O[𝓝 τ₀] (fun τ => u τ ^ 2) := by
        simpa [sq] using hχR_bigO.mul hlin_bigO
      exact (ha.add hb).add (hlin_bigO.pow 2)
    exact (hχ_lin.mul_isBigO hfac_bigO).congr' (Eventually.of_forall fun τ => by ring)
      (Eventually.of_forall fun τ => by ring)
  let C_K : ℝ := K * (c : ℝ) ^ 2 / (H₀ ^ 2 * aR τ₀ ^ 2)
  have hSK_u : (fun τ => aR τ₀ * U.transverseComovingDistance (χR τ) -
      (c : ℝ) / H₀ * (u τ + u τ ^ 2 / 2 + ((2 + q₀ - C_K) / 6) * u τ ^ 3)) =o[𝓝 τ₀]
      (fun τ => u τ ^ 3) := by
    have h1 := hSK_comp.const_mul_left (aR τ₀)
    have h2 := hχR_taylor.const_mul_left (aR τ₀)
    have h3 := hχR_cube.const_mul_left (-(aR τ₀ * K / 6))
    refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun τ => ?_)
      (Eventually.of_forall fun _ => rfl)
    dsimp only [Pχ, C_K]
    field_simp [ha₀_ne, hH₀_ne]
    ring
  have hlittleO_R := combine_third_order_asymptotics hu_tendsto
    (hzR_cd.continuousOn.continuousAt (hs_open.mem_nhds hτ₀_s)) hzR_taylor hSK_u
  have hpull : Tendsto (fun t : Time => t.val) (𝓝[<] t₀) (𝓝 τ₀) :=
    (toRealCLE.continuous.tendsto t₀).mono_left nhdsWithin_le_nhds
  have hlittleO : (fun tₑ => dL tₑ - (c : ℝ) / H₀ * (z tₑ + (1 - q₀) / 2 * z tₑ ^ 2 -
      (1 - q₀ - 3 * q₀ ^ 2 + j₀ + K * (c : ℝ) ^ 2 / (H₀ ^ 2 * U.a t₀ ^ 2)) / 6 * z tₑ ^ 3))
      =o[𝓝[<] t₀] (fun tₑ => z tₑ ^ 3) :=
    hlittleO_R.comp_tendsto hpull
  have hbigO : (fun tₑ => dL tₑ - (c : ℝ) / H₀ * (z tₑ + (1 - q₀) / 2 * z tₑ ^ 2)) =O[𝓝[<] t₀]
      (fun tₑ => z tₑ ^ 3) := by
    have h1 := hlittleO.isBigO
    have h2 : (fun tₑ => -((c : ℝ) / H₀ *
        ((1 - q₀ - 3 * q₀ ^ 2 + j₀ + C_K) / 6)) * z tₑ ^ 3) =O[𝓝[<] t₀] (fun tₑ => z tₑ ^ 3) :=
      (isBigO_refl _ _).const_mul_left _
    exact (h1.add h2).congr' (Eventually.of_forall fun tₑ => by dsimp only [C_K, aR]; ring)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨hz_tendsto, ⟨t₁, ht₁_lt, hz_strictAnti⟩, hbigO, hlittleO⟩

end WantedExt.Physics

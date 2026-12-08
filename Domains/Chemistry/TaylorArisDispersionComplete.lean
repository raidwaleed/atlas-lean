/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor–Aris dispersion in a circular tube -/

open Set

namespace WantedExt.Chemistry

/-- In steady, fully developed Poiseuille flow through a straight circular tube of radius
`R > 0`, a passive, nonreacting solute with constant isotropic molecular diffusivity `D > 0`
and an impermeable wall has long-time effective axial diffusivity
`D + U ^ 2 * R ^ 2 / (48 * D)`, where `U` is the signed cross-sectional mean velocity.
The hypothesis `hU` identifies this mean with the existing pipe flow; it can be instantiated
using `FlowCoordinateBernoulli.pipeMeanVelocity_eq` with `U = G * R ^ 2 / (8 * μ)`.

The radial correction is twice continuously differentiable on `[0, R]`, regular at the axis,
with zero normal derivative at the wall and zero weighted mean. Derivatives at the endpoints
are taken within `[0, R]`. Its averaged flux defines the effective coefficient independently
of the claimed formula. The statement includes existence of a correction, its gradient, the
flux/energy identity and polynomial mean giving the factor `1/48`. The enhancement is
nonnegative, positive for nonzero `U`, zero at `U = 0`, and invariant under flow reversal.

This coefficient belongs to the long-time, cross-sectionally averaged Taylor–Aris model,
after transverse diffusion has sampled the section, at times long compared with `R ^ 2 / D`
and away from tube-end effects. It does not assert an exact one-dimensional concentration
profile at every time.

Sources: R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*,
Proceedings of the Royal Society A 235 (1956), 67–77,
https://doi.org/10.1098/rspa.1956.0065; H. S. Fogler, *Elements of Chemical Reaction
Engineering*, 5th ed., §18.4.4, Eq. (18-33). -/
public theorem taylorAris_dispersion {μ R D : ℝ} (G U z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hD : 0 < D)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) :
    let mean : (ℝ → ℝ) → ℝ := fun f => (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * f r
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
    let radialDeriv : (ℝ → ℝ) → ℝ → ℝ := fun χ => derivWithin χ (Icc 0 R)
    let IsCorrector : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun V v χ =>
      ContDiffOn ℝ 2 χ (Icc 0 R) ∧
        (∀ r ∈ Ioo 0 R,
          -D * deriv (fun s => s * radialDeriv χ s) r = r * (v r - V)) ∧
        radialDeriv χ 0 = 0 ∧ radialDeriv χ R = 0 ∧ mean χ = 0
    let effective : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun V v χ =>
      D + mean (fun r => (v r - V) * χ r)
    (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (∃ χ, IsCorrector U u χ) ∧
      mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 ∧
      ∀ χ, IsCorrector U u χ →
        (∀ r ∈ Icc 0 R,
          radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) ∧
        effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) ∧
        effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) ∧
        D ≤ effective U u χ ∧
        (U ≠ 0 → D < effective U u χ) ∧
        (U = 0 → effective U u χ = D) ∧
        IsCorrector (-U) (fun r => -u r) (fun r => -χ r) ∧
        effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ := by
  intro mean u radialDeriv IsCorrector effective
  have hU_eq : U = G * R ^ 2 / (8 * μ) := by
    rw [← hU, FlowCoordinateBernoulli.pipeMeanVelocity_eq hμ hR G z]
  have hu_eq : ∀ r : ℝ, u r = 2 * U * (1 - r ^ 2 / R ^ 2) := by
    intro r
    simp only [u, FlowCoordinateBernoulli.pipePoiseuilleVelocity,
      FlowCoordinateBernoulli.crossSectionPoint, WithLp.ofLp_toLp, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [hU_eq]
    field_simp [hμ.ne', hR.ne']
    ring
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) R) := uniqueDiffOn_Icc hR
  -- Polynomial mean giving the Taylor–Aris factor `R ^ 2 / 12`
  have hpoly_mean : mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 := by
    simp only [mean]
    let F : ℝ → ℝ := fun r => r ^ 4 / 4 - r ^ 6 / (3 * R ^ 2) + r ^ 8 / (8 * R ^ 4)
    have hFderiv : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt F (r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (4 * r ^ 3 / 4) r :=
        (hasDerivAt_pow 4 r).div_const 4
      have h2 : HasDerivAt (fun x : ℝ => x ^ 6 / (3 * R ^ 2)) (6 * r ^ 5 / (3 * R ^ 2)) r :=
        (hasDerivAt_pow 6 r).div_const (3 * R ^ 2)
      have h3 : HasDerivAt (fun x : ℝ => x ^ 8 / (8 * R ^ 4)) (8 * r ^ 7 / (8 * R ^ 4)) r :=
        (hasDerivAt_pow 8 r).div_const (8 * R ^ 4)
      convert (h1.sub h2).add h3 using 1
      field_simp [hR.ne']
      ring
    have hint : ∫ r in (0 : ℝ)..R, r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = F R - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 R)
    rw [hint]
    simp only [F]
    field_simp [hR.ne']
    ring
  -- Explicit polynomial corrector `χ₀`
  let χ₀ : ℝ → ℝ := fun r => -(U / (4 * D)) * (r ^ 2 - r ^ 4 / (2 * R ^ 2) - R ^ 2 / 3)
  have hχ₀_hasDeriv : ∀ r : ℝ, HasDerivAt χ₀ (-(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) r := by
    intro r
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
    have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / (2 * R ^ 2)) (4 * r ^ 3 / (2 * R ^ 2)) r :=
      (hasDerivAt_pow 4 r).div_const (2 * R ^ 2)
    have h3 : HasDerivAt (fun _ : ℝ => R ^ 2 / 3) 0 r := hasDerivAt_const r _
    convert ((h1.sub h2).sub h3).const_mul (-(U / (4 * D))) using 1
    field_simp [hD.ne', hR.ne']
    ring
  have hχ₀_rderiv : ∀ r ∈ Icc 0 R, radialDeriv χ₀ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2) := by
    intro r hr
    exact (hχ₀_hasDeriv r).hasDerivWithinAt.derivWithin (huniq r hr)
  have hχ₀_corr : IsCorrector U u χ₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hcont : ContDiff ℝ 2 χ₀ := by
        dsimp only [χ₀]
        fun_prop
      exact hcont.contDiffOn
    · intro r hr
      have hopen : Ioo (0 : ℝ) R ∈ nhds r := isOpen_Ioo.mem_nhds hr
      have heq : (fun s => s * radialDeriv χ₀ s) =ᶠ[nhds r]
          fun s => -(U / (2 * D)) * (s ^ 2 - s ^ 4 / R ^ 2) := by
        filter_upwards [hopen] with s hs
        rw [hχ₀_rderiv s (Ioo_subset_Icc_self hs)]
        field_simp [hD.ne', hR.ne']
      have hhd : HasDerivAt (fun s => -(U / (2 * D)) * (s ^ 2 - s ^ 4 / R ^ 2))
          (-(U / (2 * D)) * (2 * r - 4 * r ^ 3 / R ^ 2)) r := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
        have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / R ^ 2) (4 * r ^ 3 / R ^ 2) r :=
          (hasDerivAt_pow 4 r).div_const (R ^ 2)
        convert (h1.sub h2).const_mul (-(U / (2 * D))) using 1
        ring
      rw [heq.deriv_eq, hhd.deriv, hu_eq r]
      field_simp [hD.ne', hR.ne']
      ring
    · rw [hχ₀_rderiv 0 ⟨le_refl 0, hR.le⟩]
      ring
    · rw [hχ₀_rderiv R ⟨hR.le, le_refl R⟩, div_self (sq_pos_of_pos hR).ne']
      ring
    · simp only [mean]
      let G₀ : ℝ → ℝ := fun r =>
        -(U / (4 * D)) * (r ^ 4 / 4 - r ^ 6 / (12 * R ^ 2) - R ^ 2 * r ^ 2 / 6)
      have hG₀ : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt G₀ (r * χ₀ r) r := by
        intro r _
        have h1 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (4 * r ^ 3 / 4) r :=
          (hasDerivAt_pow 4 r).div_const 4
        have h2 : HasDerivAt (fun x : ℝ => x ^ 6 / (12 * R ^ 2)) (6 * r ^ 5 / (12 * R ^ 2)) r :=
          (hasDerivAt_pow 6 r).div_const (12 * R ^ 2)
        have h3 : HasDerivAt (fun x : ℝ => R ^ 2 * x ^ 2 / 6) (R ^ 2 * (2 * r ^ 1) / 6) r :=
          ((hasDerivAt_pow 2 r).const_mul (R ^ 2)).div_const 6
        convert ((h1.sub h2).sub h3).const_mul (-(U / (4 * D))) using 1
        dsimp only [χ₀]
        field_simp [hD.ne', hR.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG₀
        (Continuous.intervalIntegrable (by dsimp only [χ₀]; fun_prop) 0 R)]
      simp only [G₀]
      field_simp [hD.ne', hR.ne']
      ring
  -- Properties for an arbitrary corrector `χ`
  refine ⟨fun r _ => hu_eq r, ⟨χ₀, hχ₀_corr⟩, hpoly_mean, fun χ hχ => ?_⟩
  rcases hχ with ⟨hC2, hode, hbc0, hbcR, hmean0⟩
  have hC1_rderiv : ContDiffOn ℝ 1 (radialDeriv χ) (Icc 0 R) :=
    hC2.derivWithin huniq (by norm_num)
  have hcont_χ : ContinuousOn χ (Icc 0 R) := hC2.continuousOn
  have hcont_rderiv : ContinuousOn (radialDeriv χ) (Icc 0 R) := hC1_rderiv.continuousOn
  -- 1. Uniqueness of radial gradient
  have hgrad : ∀ r ∈ Icc 0 R, radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2) := by
    let g : ℝ → ℝ := fun s => s * radialDeriv χ s - (-(U / (2 * D)) * (s ^ 2 - s ^ 4 / R ^ 2))
    have hg_cont : ContinuousOn g (Icc 0 R) := by
      dsimp only [g]
      exact (continuousOn_id.mul hcont_rderiv).sub (by fun_prop)
    have hg_hasDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt g 0 r := by
      intro r hr
      have hopen : Ioo (0 : ℝ) R ∈ nhds r := isOpen_Ioo.mem_nhds hr
      have hdiff_rd : DifferentiableAt ℝ (radialDeriv χ) r :=
        ((hC1_rderiv.differentiableOn (by simp)).differentiableAt (Filter.mem_of_superset hopen
          Ioo_subset_Icc_self))
      have hdiff1 : DifferentiableAt ℝ (fun s => s * radialDeriv χ s) r :=
        differentiableAt_id.mul hdiff_rd
      have hhd2 : HasDerivAt (fun s => -(U / (2 * D)) * (s ^ 2 - s ^ 4 / R ^ 2))
          (-(U / (2 * D)) * (2 * r - 4 * r ^ 3 / R ^ 2)) r := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
        have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / R ^ 2) (4 * r ^ 3 / R ^ 2) r :=
          (hasDerivAt_pow 4 r).div_const (R ^ 2)
        convert (h1.sub h2).const_mul (-(U / (2 * D))) using 1
        ring
      have hode_r := hode r hr
      rw [hu_eq r] at hode_r
      have hderiv_s : deriv (fun s => s * radialDeriv χ s) r =
          -(r * (2 * U * (1 - r ^ 2 / R ^ 2) - U)) / D := by
        rw [eq_div_iff hD.ne']
        linarith
      convert hdiff1.hasDerivAt.sub hhd2 using 1
      rw [hderiv_s]
      field_simp [hD.ne', hR.ne']
      ring
    have hg_const : ∀ r ∈ Icc 0 R, g r = g 0 := by
      intro r hr
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        (hg_cont.mono (Icc_subset_Icc_right hr.2))
        (fun x hx => hg_hasDeriv x ⟨hx.1, lt_of_lt_of_le hx.2 hr.2⟩)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hrpos
    · rw [hbc0]; ring
    · have hgr := hg_const r hr
      simp only [g, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, mul_zero] at hgr
      have hmul : r * radialDeriv χ r = -(U / (2 * D)) * (r ^ 2 - r ^ 4 / R ^ 2) := by linarith
      have hdiv : radialDeriv χ r = (-(U / (2 * D)) * (r ^ 2 - r ^ 4 / R ^ 2)) / r :=
        eq_div_of_mul_eq hrpos.ne' (by linarith)
      rw [hdiv]
      field_simp [hrpos.ne', hD.ne', hR.ne']
  -- 2. Flux / energy identity via integration by parts
  have hflux : effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) := by
    let F : ℝ → ℝ := fun s => s * radialDeriv χ s * χ s
    have hF_cont : ContinuousOn F (Icc 0 R) :=
      (continuousOn_id.mul hcont_rderiv).mul hcont_χ
    have hF_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt F
        (-(r * (u r - U)) / D * χ r + r * radialDeriv χ r ^ 2) r := by
      intro r hr
      have hopen : Ioo (0 : ℝ) R ∈ nhds r := isOpen_Ioo.mem_nhds hr
      have hnhds : Icc (0 : ℝ) R ∈ nhds r := Filter.mem_of_superset hopen Ioo_subset_Icc_self
      have hdiff_rd : DifferentiableAt ℝ (radialDeriv χ) r :=
        (hC1_rderiv.differentiableOn (by simp)).differentiableAt hnhds
      have hdiff_srd : DifferentiableAt ℝ (fun s => s * radialDeriv χ s) r :=
        differentiableAt_id.mul hdiff_rd
      have hdiff_χ : DifferentiableAt ℝ χ r :=
        (hC2.differentiableOn (by simp)).differentiableAt hnhds
      have hhd_χ : HasDerivAt χ (radialDeriv χ r) r := by
        have h1 := hdiff_χ.hasDerivAt
        have h2 : deriv χ r = radialDeriv χ r :=
          (h1.hasDerivWithinAt.derivWithin (huniq r (Ioo_subset_Icc_self hr))).symm
        rwa [h2] at h1
      have hhd_srd : HasDerivAt (fun s => s * radialDeriv χ s) (-(r * (u r - U)) / D) r := by
        have h1 := hdiff_srd.hasDerivAt
        have h2 : deriv (fun s => s * radialDeriv χ s) r = -(r * (u r - U)) / D := by
          have := hode r hr
          rw [eq_div_iff hD.ne']
          linarith
        rwa [h2] at h1
      convert hhd_srd.mul hhd_χ using 1
      ring
    have hint1 : IntervalIntegrable (fun r => -(r * (u r - U)) / D * χ r)
        MeasureTheory.volume 0 R := by
      have hu_cont : ContinuousOn u (Icc 0 R) := by
        have : u = fun r => 2 * U * (1 - r ^ 2 / R ^ 2) := funext hu_eq
        rw [this]
        fun_prop
      have hcont : ContinuousOn (fun r => -(r * (u r - U)) / D * χ r) (Icc 0 R) :=
        (((continuousOn_id.mul (hu_cont.sub continuousOn_const)).neg).div_const D).mul hcont_χ
      exact hcont.intervalIntegrable_of_Icc hR.le
    have hint2 : IntervalIntegrable (fun r => r * radialDeriv χ r ^ 2)
        MeasureTheory.volume 0 R :=
      (continuousOn_id.mul (hcont_rderiv.pow 2)).intervalIntegrable_of_Icc hR.le
    have hftc : ∫ r in (0 : ℝ)..R, (-(r * (u r - U)) / D * χ r + r * radialDeriv χ r ^ 2) =
        F R - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv
        (hint1.add hint2)
    have hFR : F R = 0 := by simp [F, hbcR]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hFR, hF0, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
    have hrew : (∫ r in (0 : ℝ)..R, -(r * (u r - U)) / D * χ r) =
        -(1 / D) * ∫ r in (0 : ℝ)..R, r * ((u r - U) * χ r) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hrew] at hftc
    have hint_eq : ∫ r in (0 : ℝ)..R, r * ((u r - U) * χ r) =
        D * ∫ r in (0 : ℝ)..R, r * radialDeriv χ r ^ 2 := by
      have : (1 / D) * ∫ r in (0 : ℝ)..R, r * ((u r - U) * χ r) =
          ∫ r in (0 : ℝ)..R, r * radialDeriv χ r ^ 2 := by linarith
      rw [← this]
      field_simp [hD.ne']
    simp only [effective, mean, add_sub_cancel_left]
    rw [hint_eq]
    ring
  -- 3. Effective diffusivity formula `D + U^2 R^2 / (48 D)`
  have heff : effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) := by
    have hmean_sq : mean (fun r => radialDeriv χ r ^ 2) =
        (U ^ 2 / (4 * D ^ 2)) * mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) := by
      simp only [mean]
      have hcongr : ∫ r in (0 : ℝ)..R, r * radialDeriv χ r ^ 2 =
          ∫ r in (0 : ℝ)..R, (U ^ 2 / (4 * D ^ 2)) * (r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hR.le] at hr
        rw [hgrad r hr]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
      ring
    have hsub : effective U u χ - D = U ^ 2 * R ^ 2 / (48 * D) := by
      rw [hflux, hmean_sq, hpoly_mean]
      field_simp [hD.ne']
      ring
    linarith
  -- 4. Sign, strict enhancement, zero velocity, and flow reversal
  have hle : D ≤ effective U u χ := by
    rw [heff]
    have : 0 ≤ U ^ 2 * R ^ 2 / (48 * D) := by positivity
    linarith
  have hlt : U ≠ 0 → D < effective U u χ := by
    intro hUne
    rw [heff]
    have : 0 < U ^ 2 * R ^ 2 / (48 * D) := by positivity
    linarith
  have hzero : U = 0 → effective U u χ = D := by
    intro hU0
    rw [heff, hU0]
    ring
  have hrev_corr : IsCorrector (-U) (fun r => -u r) (fun r => -χ r) := by
    have hrderiv_neg : ∀ r : ℝ, radialDeriv (fun s => -χ s) r = -radialDeriv χ r :=
      fun r => derivWithin.neg
    refine ⟨hC2.neg, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hfun : (fun s => s * radialDeriv (fun x => -χ x) s) =
          fun s => -(s * radialDeriv χ s) := by
        funext s
        rw [hrderiv_neg s, mul_neg]
      rw [hfun, deriv.fun_neg]
      have := hode r hr
      linarith
    · rw [hrderiv_neg 0, hbc0, neg_zero]
    · rw [hrderiv_neg R, hbcR, neg_zero]
    · simp only [mean]
      have hfun : (fun r => r * -χ r) = fun r => -(r * χ r) := funext fun r => by ring
      rw [hfun, intervalIntegral.integral_neg]
      simp only [mean] at hmean0
      linarith
  have hrev_eff : effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ := by
    simp only [effective, mean]
    congr 2
    refine intervalIntegral.integral_congr fun r _ => by ring
  exact ⟨hgrad, hflux, heff, hle, hlt, hzero, hrev_corr, hrev_eff⟩

end WantedExt.Chemistry

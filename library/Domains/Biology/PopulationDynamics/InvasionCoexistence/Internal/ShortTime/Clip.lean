/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.ShortTime.Expansion
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Short-time mean, second moments and Fourier transform of the displacement, clipped to a fixed
ball and seen at the scale of the square root of the elapsed time. -/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {M : Set (Fin n → ℝ≥0)} {F : (Fin n → ℝ) → ℝ}

/- A linear differential equation known up to an error in its integrated form. -/
private theorem integral_equation_bound {ψ : ℝ → ℝ} (hψ : Continuous ψ) {h l c e : ℝ} (hh : 0 < h)
    (hl : 0 ≤ l) (H : ∀ t ∈ Icc 0 h, |ψ t - c + l / h * ∫ s in (0 : ℝ)..t, ψ s| ≤ e) :
    |ψ h - c * Real.exp (-l)| ≤ e * (1 + l) := by
  have he : 0 ≤ e := (abs_nonneg _).trans (H 0 ⟨le_rfl, hh.le⟩)
  have hG (t : ℝ) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, ψ s) (ψ t) t :=
    (hψ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE (t : ℝ) :
      HasDerivAt (fun t => Real.exp (l / h * t)) (Real.exp (l / h * t) * (l / h)) t := by
    simpa using ((hasDerivAt_id t).const_mul (l / h)).exp
  let D : ℝ → ℝ := fun t =>
    Real.exp (l / h * t) * (l / h * ∫ s in (0 : ℝ)..t, ψ s) - c * (Real.exp (l / h * t) - 1)
  have hD (t : ℝ) : HasDerivAt D
      (l / h * Real.exp (l / h * t) * (ψ t - c + l / h * ∫ s in (0 : ℝ)..t, ψ s)) t := by
    refine (((hE t).mul ((hG t).const_mul (l / h))).sub
      (((hE t).sub_const 1).const_mul c)).congr_deriv ?_
    ring
  have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (a := 0) (b := h)
    (C := l / h * Real.exp l * e) (fun t _ => (hD t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have h₂ : l / h * t ≤ l := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hh]
        exact mul_le_mul_of_nonneg_left ht.2.le hl
      gcongr
      exact H t ⟨ht.1, ht.2.le⟩) h ⟨hh.le, le_rfl⟩
  have h₂ : l / h * h = l := by field_simp
  have h₃ : D 0 = 0 := by simp [D]
  have h₇ : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₄ : ψ h - c * Real.exp (-l) =
      (ψ h - c + l / h * ∫ s in (0 : ℝ)..h, ψ s) - Real.exp (-l) * D h := by
    simp only [D, h₂]
    linear_combination (l / h * (∫ s in (0 : ℝ)..h, ψ s) - c) * h₇
  rw [h₃, sub_zero, sub_zero, Real.norm_eq_abs] at h₁
  rw [h₄]
  refine (abs_sub _ _).trans ?_
  have h₅ := H h ⟨hh.le, le_rfl⟩
  have h₆ : |Real.exp (-l) * D h| ≤ l * e := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-l) * |D h| ≤ Real.exp (-l) * (l / h * Real.exp l * e * h) := by gcongr
      _ = (l / h * h) * e * (Real.exp (-l) * Real.exp l) := by ring
      _ = l * e := by rw [h₂, h₇, mul_one]
  linarith

/- A smooth function equal to one on the unit ball, with support in the ball of radius two. -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/- A coordinate of the displacement, unchanged in the unit ball and zero far away. -/
noncomputable def clip (i : Fin n) (u : Fin n → ℝ) : ℝ := bump n u * u i

theorem clip_contDiff (i : Fin n) : ContDiff ℝ 2 (clip i) :=
  (bump n).contDiff.mul (contDiff_apply ℝ (fun _ => ℝ) i)

private theorem clip_compact (i : Fin n) : HasCompactSupport (clip i) :=
  (bump n).hasCompactSupport.mul_right

private theorem clip_zero (i : Fin n) : clip i 0 = 0 := by simp [clip]

theorem clip_eq {i : Fin n} {u : Fin n → ℝ} (hu : ‖u‖ ≤ 1) : clip i u = u i := by
  rw [clip, (bump n).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu), one_mul]

theorem abs_clip_le (i : Fin n) (u : Fin n → ℝ) : |clip i u| ≤ 2 := by
  rw [clip, abs_mul, abs_of_nonneg (bump n).nonneg]
  by_cases hu : 2 ≤ ‖u‖
  · rw [(bump n).zero_of_le_dist (by rwa [dist_zero_right])]
    simp
  · have := norm_le_pi_norm u i
    rw [Real.norm_eq_abs] at this
    nlinarith [(bump n).nonneg (x := u), (bump n).le_one (x := u), abs_nonneg (u i)]

private theorem clip_eventuallyEq (i : Fin n) : clip i =ᶠ[𝓝 0] fun u => u i := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : Fin n → ℝ) one_pos] with u hu
  exact clip_eq (mem_closedBall_zero_iff.mp hu)

private theorem generator_clip (i : Fin n) (x : Fin n → ℝ≥0) (k : Fin m) :
    d.generator (moved (only k) (clip i) x) (x, k) = x i * d.f i (x, k) := by
  have h₁ (y v : Fin n → ℝ) : fderiv ℝ (fun u : Fin n → ℝ => u i) y v = v i := by
    rw [(hasFDerivAt_apply i y).fderiv]
    simp
  have h₂ (v : Fin n → ℝ) : (fun y => fderiv ℝ (clip i) y v) =ᶠ[𝓝 0] fun _ => v i := by
    filter_upwards [(clip_eventuallyEq i).fderiv (𝕜 := ℝ)] with y hy
    rw [hy, h₁]
  simp [generator_moved (clip_contDiff i), (h₂ _).fderiv_eq (𝕜 := ℝ), (h₂ _).eq_of_nhds, clip_zero,
    only, Pi.single_apply]

private theorem generator_clip_sq (i : Fin n) (x : Fin n → ℝ≥0) (k : Fin m) :
    d.generator (moved (only k) (fun u => clip i u ^ 2) x) (x, k) =
      (x i * d.g i (x, k)) ^ 2 * (d.Γ.transpose * d.Γ) i i := by
  have h (y : Fin n → ℝ) : HasFDerivAt (fun u : Fin n → ℝ => u i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y := hasFDerivAt_apply i y
  have h₀ (y : Fin n → ℝ) : HasFDerivAt (fun u : Fin n → ℝ => u i ^ 2)
      ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y := by
    simpa using (h y).pow 2
  have h₁ (v : Fin n → ℝ) : (fun y => fderiv ℝ (fun u : Fin n → ℝ => clip i u ^ 2) y v) =ᶠ[𝓝 0]
      fun y => 2 * y i * v i := by
    have : (fun u : Fin n → ℝ => clip i u ^ 2) =ᶠ[𝓝 0] fun u => u i ^ 2 :=
      (clip_eventuallyEq i).mono fun u hu => by simp only [hu]
    filter_upwards [this.fderiv (𝕜 := ℝ)] with y hy
    rw [hy, (h₀ y).fderiv]
    simp
  have h₂ (v w : Fin n → ℝ) : fderiv ℝ (fun y : Fin n → ℝ => 2 * y i * v i) 0 w =
      2 * w i * v i := by
    have : HasFDerivAt (fun y : Fin n → ℝ => 2 * y i * v i)
        ((2 * v i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) 0 := by
      refine (((h 0).const_mul 2).mul_const (v i)).congr_fderiv ?_
      ext w
      simp
      ring
    rw [this.fderiv]
    simp
    ring
  rw [show ((x i : ℝ) * d.g i (x, k)) ^ 2 * (d.Γ.transpose * d.Γ) i i =
    x i * x i * d.g i (x, k) * d.g i (x, k) * (d.Γ.transpose * d.Γ) i i by ring]
  simp only [generator_moved ((clip_contDiff i).pow 2), sub_self, (h₁ _).fderiv_eq (𝕜 := ℝ),
    (h₁ _).eq_of_nhds, h₂, clip_zero]
  simp [only, Pi.single_apply]

/- Mean displacement within the starting mode. -/
theorem tendsto_mean (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (i : Fin n)
    (k : Fin m) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, only k z.2 * clip i (coords z.1 - coords p.2) ∂K p.1 (p.2, k)) / p.1 -
        p.2 i * d.f i (p.2, k)) (short M) (𝓝 0) := by
  have h := tendsto_expansion hd hK hM (clip_contDiff i) (clip_compact i) (only k) k
  simpa only [generator_clip, clip_zero, mul_zero, sub_zero] using h

/- Second moment of the displacement within the starting mode. -/
theorem tendsto_square (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (i : Fin n)
    (k : Fin m) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, only k z.2 * clip i (coords z.1 - coords p.2) ^ 2 ∂K p.1 (p.2, k)) / p.1 -
        (p.2 i * d.g i (p.2, k)) ^ 2 * (d.Γ.transpose * d.Γ) i i) (short M) (𝓝 0) := by
  have hs : HasCompactSupport fun u : Fin n → ℝ => clip i u ^ 2 :=
    (clip_compact i).comp_left (g := (· ^ 2)) (by simp)
  have h := tendsto_expansion hd hK hM ((clip_contDiff i).pow 2) hs (only k) k
  simpa only [generator_clip_sq, clip_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] using h

/- The covariance form through the generator of the square. -/
private theorem carre_eq (hd : Regular d) (hF : ContDiff ℝ 2 F) (x : Fin n → ℝ≥0) (z : State n m) :
    carre d (fun y => F (y - coords x)) z =
      d.generator (moved (fun _ => 1) (fun u => F u ^ 2) x) z -
        2 * F (coords z.1 - coords x) * d.generator (moved (fun _ => 1) F x) z := by
  have h := generator_comp (z := z) (ρ := fun v => v ^ 2) hd
    (hF.comp (contDiff_id.sub (contDiff_const (c := coords x)))).contDiffAt
    (contDiff_id.pow 2).contDiffAt
  have h₁ : deriv (fun v : ℝ => v ^ 2) = fun v => 2 * v := by
    ext v
    simp
  have h₂ (v : ℝ) : deriv (fun v : ℝ => 2 * v) v = 2 := by simp
  simp only [h₁, h₂, Function.comp_def, id] at h
  have h₃ : moved (fun _ : Fin m => 1) (fun u => F u ^ 2) x = fun _ y => F (y - coords x) ^ 2 := by
    ext l y
    simp [moved]
  have h₄ : moved (fun _ : Fin m => 1) F x = fun _ y => F (y - coords x) := by
    ext l y
    simp [moved]
  rw [h₃, h₄, h]
  ring

/- A linear form of the clipped displacement. -/
noncomputable def form (ξ : Fin n → ℝ) (u : Fin n → ℝ) : ℝ := ∑ i, ξ i * clip i u

theorem form_contDiff (ξ : Fin n → ℝ) : ContDiff ℝ 2 (form ξ) :=
  ContDiff.sum fun i _ => contDiff_const.mul (clip_contDiff i)

private theorem form_compact (ξ : Fin n → ℝ) : HasCompactSupport (form ξ) := by
  have : form ξ = fun u => bump n u * ∑ i, ξ i * u i := by
    ext u
    simp only [form, clip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact (bump n).hasCompactSupport.mul_right

private theorem form_zero (ξ : Fin n → ℝ) : form ξ 0 = 0 := by simp [form, clip_zero]

theorem continuous_wave (ξ : Fin n → ℝ) (a : ℝ) (x : Fin n → ℝ≥0) {r : ℝ → ℝ}
    (hr : Continuous r) :
    Continuous fun z : State n m => r (form ξ (coords z.1 - coords x) / a) :=
  hr.comp (((form_contDiff ξ).continuous.comp ((continuous_coords.comp continuous_fst).sub
    continuous_const)).div_const _)

/- Variance of a linear form of the noise at a density and a mode. -/
def spread (d : EcologicalCoefficients n m) (k : Fin m) (ξ : Fin n → ℝ) (x : Fin n → ℝ≥0) : ℝ :=
  ∑ j, (∑ i, d.Γ j i * ((x i : ℝ) * d.g i (x, k) * ξ i)) ^ 2

private theorem carre_form (ξ : Fin n → ℝ) (x : Fin n → ℝ≥0) (k : Fin m) :
    carre d (fun y => form ξ (y - coords x)) (x, k) = spread d k ξ x := by
  have h₁ : form ξ =ᶠ[𝓝 0] fun u => ∑ i, ξ i * u i := by
    filter_upwards [eventually_all.mpr fun i : Fin n => clip_eventuallyEq i] with u hu
    simp [form, hu]
  have h₂ : HasFDerivAt (fun u : Fin n → ℝ => ∑ i, ξ i * u i)
      (∑ i, ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) 0 := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have : HasFDerivAt (fun u : Fin n → ℝ => u i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) 0 := hasFDerivAt_apply i 0
    exact this.const_mul (ξ i)
  have h₃ (i : Fin n) : fderiv ℝ (fun y => form ξ (y - coords x)) (coords x) (Pi.single i 1) =
      ξ i := by
    rw [fderiv_comp_sub, sub_self, h₁.fderiv_eq, h₂.fderiv]
    simp [Pi.single_apply]
  simp only [carre_sum_sq, h₃, spread]

/- The generator of a wave in a linear form of the clipped displacement, at scale `a`. -/
private theorem generator_wave (hd : Regular d) (hF : ContDiff ℝ 2 F) {r : ℝ → ℝ}
    (hr : ContDiff ℝ 2 r) (hr₂ : ∀ v, deriv (deriv r) v = -r v) (a : ℝ) (x : Fin n → ℝ≥0)
    (z : State n m) :
    d.generator (moved (fun _ => 1) (fun u => r (F u / a) - r 0) x) z =
      deriv r (F (coords z.1 - coords x) / a) / a * d.generator (moved (fun _ => 1) F x) z -
        r (F (coords z.1 - coords x) / a) / (2 * a ^ 2) *
          carre d (fun y => F (y - coords x)) z := by
  have h₁ (v : ℝ) : HasDerivAt (fun v => r (v / a) - r 0) (deriv r (v / a) / a) v := by
    have := (hr.differentiable two_ne_zero (v / a)).hasDerivAt.comp v
      ((hasDerivAt_id v).div_const a)
    simpa [Function.comp_def, div_eq_mul_inv] using this.sub_const (r 0)
  have h₂ (v : ℝ) : deriv (fun v => deriv r (v / a) / a) v = -r (v / a) / a ^ 2 := by
    have h₃ : ContDiff ℝ 1 (deriv r) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) r by
      simpa [one_add_one_eq_two] using hr)).2.2
    have := ((h₃.differentiable one_ne_zero (v / a)).hasDerivAt.comp v
      ((hasDerivAt_id v).div_const a)).div_const a
    rw [Function.comp_def] at this
    rw [show (fun v => deriv r (v / a) / a) = fun v => deriv r (id v / a) / a from rfl, this.deriv,
      hr₂]
    ring
  have h := generator_comp (z := z) (ρ := fun v => r (v / a) - r 0) hd
    (hF.comp (contDiff_id.sub (contDiff_const (c := coords x)))).contDiffAt
    ((hr.comp (contDiff_id.div_const a)).sub contDiff_const).contDiffAt
  simp only [funext fun v => (h₁ v).deriv, h₂, Function.comp_def, id] at h
  have h₃ : moved (fun _ : Fin m => 1) (fun u => r (F u / a) - r 0) x =
      fun _ y => r (F (y - coords x) / a) - r 0 := by
    ext l y
    simp [moved]
  have h₄ : moved (fun _ : Fin m => 1) F x = fun _ y => F (y - coords x) := by
    ext l y
    simp [moved]
  rw [h₃, h₄, h]
  ring

private theorem spread_nonneg (d : EcologicalCoefficients n m) (k : Fin m) (ξ : Fin n → ℝ)
    (x : Fin n → ℝ≥0) : 0 ≤ spread d k ξ x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_spread (hd : Regular d) (k : Fin m) (ξ : Fin n → ℝ) :
    Continuous (spread d k ξ) := by
  have g (i : Fin n) := (hd.noise i k).continuous
  unfold spread
  fun_prop

private theorem continuous_carre_moved (hd : Regular d) (hF : ContDiff ℝ 2 F) (l : Fin m) :
    Continuous fun p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) =>
      carre d (fun y => F (y - coords p.1)) (p.2, l) := by
  simp only [carre_eq hd hF]
  exact (continuous_generator_moved hd (hF.pow 2) _ l).sub ((continuous_const.mul
    (hF.continuous.comp ((continuous_coords.comp continuous_snd).sub
      (continuous_coords.comp continuous_fst)))).mul (continuous_generator_moved hd hF _ l))

private theorem exists_carre_bound (hd : Regular d) (hM : IsCompact M) (hF : ContDiff ℝ 2 F)
    (hs : HasCompactSupport F) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x ∈ M, ∀ z : State n m,
      |carre d (fun y => F (y - coords x)) z| ≤ Q := by
  obtain ⟨B, hB₀, hB⟩ := exists_generator_bound (m := m) hd hM hF hs (fun _ => 1)
  obtain ⟨B₂, hB₂₀, hB₂⟩ := exists_generator_bound (m := m) hd hM (hF.pow 2)
    (hs.comp_left (g := (· ^ 2)) (by simp)) (fun _ => 1)
  obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hs
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨B₂ + 2 * A * B, by positivity, fun x hx z => ?_⟩
  rw [carre_eq hd hF]
  refine (abs_sub _ _).trans (add_le_add (hB₂ x hx z) ?_)
  rw [abs_mul, abs_mul, abs_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hA _) zero_le_two) (hB x hx z)
    (abs_nonneg _) (by positivity)

/- The expectation of a wave solves a linear equation in time, up to a small error. -/
private theorem wave_bound (hd : Regular d) (hK : Solves d K) (ξ : Fin n → ℝ) (k : Fin m)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hr₂ : ∀ v, deriv (deriv r) v = -r v)
    (hr₀ : ∀ v, |r v| ≤ 1) (hr₁ : ∀ v, |deriv r v| ≤ 1) {h : ℝ≥0} (hp : 0 < h) (x : Fin n → ℝ≥0)
    {B η : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, |d.generator (moved (fun _ => 1) (form ξ) x) z| ≤ B)
    (hη : ∀ s : ℝ≥0, 0 < s → s ≤ h → Integrable (fun z =>
      |carre d (fun y => form ξ (y - coords x)) z - spread d k ξ x|) (K s (x, k)) ∧
        ∫ z, |carre d (fun y => form ξ (y - coords x)) z - spread d k ξ x| ∂K s (x, k) ≤ η) :
    |(∫ z, r (form ξ (coords z.1 - coords x) / √(h : ℝ)) ∂K h (x, k)) -
      r 0 * Real.exp (-(spread d k ξ x / 2))| ≤
        (√(h : ℝ) * B + η / 2) * (1 + spread d k ξ x / 2) := by
  have hF := form_contDiff ξ
  have hs := form_compact ξ
  have hp' : (0 : ℝ) < h := hp
  obtain ⟨a, ha, ha₂⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = h :=
    ⟨√(h : ℝ), Real.sqrt_pos.mpr hp', Real.sq_sqrt hp'.le⟩
  have ha₃ : √(h : ℝ) = a := by rw [← ha₂, Real.sqrt_sq ha.le]
  rw [ha₃]
  have hW : ContDiff ℝ 2 fun u => r (form ξ u / a) - r 0 :=
    (hr.comp (hF.div_const _)).sub contDiff_const
  have hWs : HasCompactSupport fun u => r (form ξ u / a) - r 0 :=
    hs.comp_left (g := fun v => r (v / a) - r 0) (by simp)
  have hri (s : ℝ≥0) : Integrable (fun z : State n m =>
      r (form ξ (coords z.1 - coords x) / a)) (K s (x, k)) := by
    have := hK.markov s
    exact .of_bound (continuous_wave ξ a x hr.continuous).aestronglyMeasurable 1
      (ae_of_all _ fun z => hr₀ _)
  have hG : Continuous fun s : ℝ => ∫ y,
      d.generator (moved (fun _ => 1) (fun u => r (form ξ u / a) - r 0) x) y ∂K s.toNNReal (x, k) :=
    (continuous_integral_time hd hK (generator_continuous hd (moved_admissible hW hWs _ x))
      (generator_compact hd (moved_admissible hW hWs _ x)) (x, k)).comp continuous_real_toNNReal
  have hψ (t : ℝ) : (∫ z, r (form ξ (coords z.1 - coords x) / a) ∂K t.toNNReal (x, k)) =
      r 0 + ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), ∫ y,
        d.generator (moved (fun _ => 1) (fun u => r (form ξ u / a) - r 0) x) y
          ∂K s.toNNReal (x, k) := by
    have := hK.markov t.toNNReal
    have h₄ := dynkin_moved hK hW hWs (fun _ => 1) x t.toNNReal (x, k)
    simp only [one_mul, sub_self, form_zero, zero_div, zero_add] at h₄
    rw [integral_sub (hri _) (integrable_const _)] at h₄
    simp only [integral_const, probReal_univ, one_smul] at h₄
    exact eq_add_of_sub_eq' h₄
  have hc : Continuous fun t : ℝ =>
      ∫ z, r (form ξ (coords z.1 - coords x) / a) ∂K t.toNNReal (x, k) := by
    simp only [hψ]
    exact continuous_const.add ((intervalIntegral.continuous_primitive
      (fun u v => hG.intervalIntegrable u v) 0).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal))
  have hc' : Continuous fun t : ℝ => spread d k ξ x / 2 / h *
      ∫ z, r (form ξ (coords z.1 - coords x) / a) ∂K t.toNNReal (x, k) :=
    continuous_const.mul hc
  have hpt (z : State n m) :
      |d.generator (moved (fun _ => 1) (fun u => r (form ξ u / a) - r 0) x) z +
        spread d k ξ x / 2 / h * r (form ξ (coords z.1 - coords x) / a)| ≤
          B / a + 1 / (2 * h) *
            |carre d (fun y => form ξ (y - coords x)) z - spread d k ξ x| := by
    rw [generator_wave hd hF hr hr₂, ← ha₂]
    have e (u v w c b : ℝ) : u / a * v - b / (2 * a ^ 2) * w + c / 2 / a ^ 2 * b =
        u / a * v - b / (2 * a ^ 2) * (w - c) := by
      field_simp
      ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_of_pos ha]
      calc _ ≤ 1 / a * B := by
            gcongr
            exacts [hr₁ _, hB z]
        _ = B / a := by ring
    · rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
      gcongr
      exact hr₀ _
  obtain ⟨D, hD⟩ := generator_bounded hd (moved_admissible hW hWs (fun _ : Fin m => 1) x)
  have h₅ := integral_equation_bound hc (l := spread d k ξ x / 2) (c := r 0)
    (e := a * B + η / 2) hp' (by linarith [spread_nonneg d k ξ x]) (fun t ht => by
      have e₁ : (∫ z, r (form ξ (coords z.1 - coords x) / a) ∂K t.toNNReal (x, k)) - r 0 +
          spread d k ξ x / 2 / h * ∫ s in (0 : ℝ)..t,
            ∫ z, r (form ξ (coords z.1 - coords x) / a) ∂K s.toNNReal (x, k) =
          ∫ s in (0 : ℝ)..t, ((∫ y, d.generator
            (moved (fun _ => 1) (fun u => r (form ξ u / a) - r 0) x) y ∂K s.toNNReal (x, k)) +
              spread d k ξ x / 2 / h *
                ∫ z, r (form ξ (coords z.1 - coords x) / a) ∂K s.toNNReal (x, k)) := by
        rw [hψ t, Real.coe_toNNReal t ht.1, intervalIntegral.integral_add
          (hG.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
        ring
      rw [e₁, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B / a + 1 / (2 * h) * η)
        fun s hs => ?_).trans ?_
      · rw [uIoc_of_le ht.1] at hs
        have := hK.markov s.toNNReal
        obtain ⟨h₆, h₇⟩ := hη s.toNNReal (Real.toNNReal_pos.mpr hs.1)
          (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2))
        have h₈ : Integrable (d.generator
            (moved (fun _ => 1) (fun u => r (form ξ u / a) - r 0) x)) (K s.toNNReal (x, k)) :=
          .of_bound (generator_continuous hd (moved_admissible hW hWs _ x)).aestronglyMeasurable D
            (ae_of_all _ hD)
        rw [← integral_const_mul, ← integral_add h₈ ((hri _).const_mul _)]
        refine (abs_integral_le_integral_abs).trans ((integral_mono
          (h₈.add ((hri _).const_mul _)).abs ((integrable_const _).add (h₆.const_mul _))
            hpt).trans ?_)
        rw [integral_add' (integrable_const _) (h₆.const_mul _), integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        gcongr
      · rw [sub_zero, abs_of_nonneg ht.1]
        have hη₀ : 0 ≤ η := (integral_nonneg fun _ => abs_nonneg _).trans (hη h hp le_rfl).2
        calc (B / a + 1 / (2 * h) * η) * t ≤ (B / a + 1 / (2 * h) * η) * h := by
              gcongr
              exact ht.2
          _ = a * B + η / 2 := by
              rw [← ha₂]
              field_simp)
  simpa only [Real.toNNReal_coe] using h₅

/- Expectations of waves in the displacement tend to those under the Gaussian law with the
covariance of the noise at the starting state, uniformly over the starts in a compact set. -/
theorem tendsto_wave (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (ξ : Fin n → ℝ)
    (k : Fin m) {r : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hr₂ : ∀ v, deriv (deriv r) v = -r v)
    (hr₀ : ∀ v, |r v| ≤ 1) (hr₁ : ∀ v, |deriv r v| ≤ 1) :
    Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂K p.1 (p.2, k)) -
        r 0 * Real.exp (-(spread d k ξ p.2 / 2))) (short M) (𝓝 0) := by
  have hF := form_contDiff ξ
  have hs := form_compact ξ
  obtain ⟨B, hB₀, hB⟩ := exists_generator_bound (m := m) hd hM hF hs (fun _ => 1)
  obtain ⟨Q, hQ₀, hQ⟩ := exists_carre_bound (m := m) hd hM hF hs
  have hS := continuous_spread hd k ξ
  have hS₁ (x) (hx : x ∈ M) : spread d k ξ x ≤ Q := by
    rw [← carre_form]
    exact (le_abs_self _).trans (hQ x hx _)
  have hg (l : Fin m) : Continuous fun p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) =>
      |carre d (fun y => form ξ (y - coords p.1)) (p.2, l) - spread d k ξ p.1| :=
    ((continuous_carre_moved hd hF l).sub (hS.comp continuous_fst)).abs
  have hgb (x) (hx : x ∈ M) (z : State n m) :
      |(|carre d (fun y => form ξ (y - coords x)) z - spread d k ξ x|)| ≤ 2 * Q := by
    rw [abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (spread_nonneg d k ξ x)]
    linarith [hQ x hx z, hS₁ x hx]
  have h₁ := tendsto_average hd hK hM
    (g := fun x z => |carre d (fun y => form ξ (y - coords x)) z - spread d k ξ x|) hg hgb k
  simp only [carre_form, sub_self, abs_zero, sub_zero] at h₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (2 * (1 + Q / 2)) := by positivity
  have h₂ : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) => √(p.1 : ℝ) * B) (short M) (𝓝 0) := by
    have : Tendsto (fun h : ℝ≥0 => √(h : ℝ) * B) (𝓝[>] 0) (𝓝 0) :=
      (((Real.continuous_sqrt.comp NNReal.continuous_coe).mul continuous_const).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    exact this.comp tendsto_fst
  obtain ⟨h₀, h₀p, h₃⟩ := eventually_short.mp
    ((h₁.eventually_lt_const hη).and (h₂.eventually_lt_const (half_pos hη)))
  refine eventually_short.mpr ⟨h₀, h₀p, fun h hp hh x hx => ?_⟩
  have h₄ := wave_bound hd hK ξ k hr hr₂ hr₀ hr₁ hp x hB₀ (hB x hx)
    (η := ε / (2 * (1 + Q / 2))) fun s hs₀ hs₁ => by
      have := hK.markov s
      have hc := continuous_of_modes
        (g := fun x z => |carre d (fun y => form ξ (y - coords x)) z - spread d k ξ x|) hg x
      exact ⟨.of_bound hc.aestronglyMeasurable (2 * Q) (ae_of_all _ (hgb x hx)),
        (h₃ s hs₀ (hs₁.trans_lt hh) x hx).1.le⟩
  have h₅ := (h₃ h hp hh x hx).2
  rw [Real.dist_eq, sub_zero]
  refine h₄.trans_lt ?_
  have h₆ := hS₁ x hx
  have h₇ := spread_nonneg d k ξ x
  calc (√(h : ℝ) * B + ε / (2 * (1 + Q / 2)) / 2) * (1 + spread d k ξ x / 2)
      ≤ (ε / (2 * (1 + Q / 2)) / 2 + ε / (2 * (1 + Q / 2)) / 2) * (1 + Q / 2) := by
        gcongr
    _ = ε / 2 := by
        field_simp
        ring
    _ < ε := half_lt_self hε

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

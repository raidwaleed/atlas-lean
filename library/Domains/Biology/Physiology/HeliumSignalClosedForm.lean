/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.AnisotropicDiffusion
public import PhyslibExt.CondensedMatter.Transport.FickDiffusion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The orientation-averaged helium-3 signal: closed form and small-b limit

This module proves the error-function closed form of the voxel signal of
the anisotropic diffusion model of helium-3 in acinar airways, and the limit of its apparent
diffusion coefficient as the diffusion weighting tends to zero.

## Main statements

* `helium3_signal_closed_form_and_small_b_limit`: the statement above.

## Implementation notes

The substitution `u = cos α` turns the orientation average into
`exp (-b D_T) (1 / 2) ∫₋₁¹ exp (-b (D_L - D_T) u²) du`, a Gaussian integral over an interval. For
the limit, the orientation average has the value `1` and the derivative `-(D_L / 3 + 2 D_T / 3)` at
`b = 0`, by differentiation under the integral sign, and the limit is minus the derivative of its
logarithm there.

## References

* [D. A. Yablonskiy et al., *Quantitative in vivo assessment of lung microstructure at the
  alveolar level with hyperpolarized ³He diffusion MRI* (Theory, Equation 5 (the closed form
  with the error function, after the averaging over $g(\alpha) = \sin\alpha/2$) and the
  Discussion)][yablonskiy2002quantitative] (not read; unverified)
* [A. Sukstanskii and D. Yablonskiy, *In vivo lung morphometry with hyperpolarized 3He diffusion
  MRI: Theoretical background* (accepted author manuscript in PubMed Central; equation numbers are
  those of that manuscript: Equation (2), for the orientation-averaged signal)][sukstanskii2008vivo]
  (not read; unverified)
-/

public section

namespace WantedExt.Biology.HeliumSignalClosedFormWanted

open Filter MeasureTheory WantedExt.Biology.AnisotropicDiffusionWanted CondensedMatter.Diffusion
open scoped Topology

/-- The substitution `u = cos α`: `∫₀^π (sin α / 2) h(cos α) dα = (1 / 2) ∫₋₁¹ h` for continuous
`h`. -/
private lemma integral_sin_mul_comp_cos {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ α in (0 : ℝ)..Real.pi, Real.sin α / 2 * h (Real.cos α) = 1 / 2 * ∫ u in (-1 : ℝ)..1, h u := by
  have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := Real.cos)
    (f' := fun α => -Real.sin α) (g := h) (fun α _ => Real.hasDerivAt_cos α)
    (by fun_prop) hh
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at h1
  have h2 : ∫ u in (-1 : ℝ)..1, h u = ∫ α in (0 : ℝ)..Real.pi, h (Real.cos α) * Real.sin α := by
    rw [← neg_neg (∫ u in (-1 : ℝ)..1, h u), ← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun α _ => ?_
    simp only [Function.comp_apply]
    ring
  rw [h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun α _ => ?_
  ring

/-- `∫₋₁¹ exp (-k u²) du = √(π / k) (1 - erfc √k)` for `k > 0`. -/
private lemma integral_gaussian_eq {k : ℝ} (hk : 0 < k) :
    ∫ u in (-1 : ℝ)..1, Real.exp (-k * u ^ 2) = √(Real.pi / k) * (1 - erfc √k) := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => Real.exp (-k * u ^ 2)) volume a b :=
    fun a b => (by fun_prop : Continuous fun u : ℝ => Real.exp (-k * u ^ 2)).intervalIntegrable _ _
  have h1 : ∫ u in (-1 : ℝ)..0, Real.exp (-k * u ^ 2) =
      ∫ u in (0 : ℝ)..1, Real.exp (-k * u ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      fun u : ℝ => Real.exp (-k * u ^ 2)
    simpa using this.symm
  have h2 : ∫ u in (0 : ℝ)..1, Real.exp (-k * u ^ 2) =
      (√k)⁻¹ * ∫ s in (0 : ℝ)..√k, Real.exp (-s ^ 2) := by
    have := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ => Real.exp (-s ^ 2)) hs.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [mul_pow, Real.sq_sqrt hk.le, neg_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1), h1, h2, erfc,
    Real.sqrt_div Real.pi_pos.le]
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring

/-- The orientation average `∫₀^π (sin α / 2) exp (-b (L cos² α + T sin² α)) dα`. -/
private noncomputable def average (L T b : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..Real.pi, Real.sin α / 2 *
    Real.exp (-b * (L * Real.cos α ^ 2 + T * Real.sin α ^ 2))

private lemma average_eq (L T b : ℝ) :
    average L T b = Real.exp (-b * T) * (1 / 2 * ∫ u in (-1 : ℝ)..1,
      Real.exp (-(b * (L - T)) * u ^ 2)) := by
  rw [← integral_sin_mul_comp_cos (by fun_prop), ← intervalIntegral.integral_const_mul, average]
  refine intervalIntegral.integral_congr fun α _ => ?_
  change Real.sin α / 2 * Real.exp (-b * (L * Real.cos α ^ 2 + T * Real.sin α ^ 2)) =
    Real.exp (-b * T) * (Real.sin α / 2 * Real.exp (-(b * (L - T)) * Real.cos α ^ 2))
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  rw [Real.sin_sq]
  ring

private lemma average_closed {L T b : ℝ} (hLT : T < L) (hb : 0 < b) :
    average L T b = Real.exp (-b * T) * √(Real.pi / (4 * b * (L - T))) *
      (1 - erfc √(b * (L - T))) := by
  have hk : 0 < b * (L - T) := mul_pos hb (sub_pos.2 hLT)
  have h1 : √(Real.pi / (4 * b * (L - T))) = 1 / 2 * √(Real.pi / (b * (L - T))) := by
    rw [show Real.pi / (4 * b * (L - T)) = (1 / 2) ^ 2 * (Real.pi / (b * (L - T))) by
      field_simp; norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [average_eq, integral_gaussian_eq hk, h1]
  ring

/-- For all real `L` and `T`, the orientation average has the value `1` and the derivative
`-(L / 3 + 2 T / 3)` at `b = 0`. -/
private lemma average_zero (L T : ℝ) :
    average L T 0 = 1 ∧ HasDerivAt (average L T) (-(L / 3 + 2 * T / 3)) 0 := by
  constructor
  · rw [average_eq]
    norm_num
  · set g : ℝ → ℝ := fun α => L * Real.cos α ^ 2 + T * Real.sin α ^ 2 with hg
    have hgc : Continuous g := by fun_prop
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := Real.pi) (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
      (F := fun b α => Real.sin α / 2 * Real.exp (-b * g α))
      (F' := fun b α => Real.sin α / 2 * (Real.exp (-b * g α) * -g α))
      (bound := fun α => Real.exp |g α| * |g α|)
      (Metric.ball_mem_nhds _ one_pos)
      (Eventually.of_forall fun b => (by fun_prop :
        Continuous fun α => Real.sin α / 2 * Real.exp (-b * g α)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun α =>
        Real.sin α / 2 * Real.exp (-0 * g α)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun α =>
        Real.sin α / 2 * (Real.exp (-0 * g α) * -g α)).aestronglyMeasurable)
      (Eventually.of_forall fun α _ b hb => ?_)
      ((by fun_prop : Continuous fun α => Real.exp |g α| * |g α|).intervalIntegrable _ _)
      (Eventually.of_forall fun α _ b _ => ?_)).2
    · have h1 : (fun b => ∫ α in (0 : ℝ)..Real.pi, Real.sin α / 2 * Real.exp (-b * g α)) =
          average L T := rfl
      rw [h1] at h
      refine h.congr_deriv ?_
      have h2 := integral_sin_mul_comp_cos (h := fun u => -(T + (L - T) * u ^ 2)) (by fun_prop)
      have h3 : ∫ α in (0 : ℝ)..Real.pi, Real.sin α / 2 * (Real.exp (-0 * g α) * -g α) =
          ∫ α in (0 : ℝ)..Real.pi, Real.sin α / 2 * -(T + (L - T) * Real.cos α ^ 2) := by
        refine intervalIntegral.integral_congr fun α _ => ?_
        simp only [hg, neg_zero, zero_mul, Real.exp_zero, one_mul, Real.sin_sq]
        ring
      rw [h3, h2, intervalIntegral.integral_neg, intervalIntegral.integral_add
        (by simp) ((by fun_prop : Continuous fun u : ℝ => (L - T) * u ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
      norm_num
      ring
    · have hb1 : |b| ≤ 1 := by
        have := mem_ball_zero_iff.1 hb
        exact this.le
      have h1 : |Real.sin α / 2| ≤ 1 := by
        rw [abs_div, abs_two]
        linarith [Real.abs_sin_le_one α]
      have h2 : -b * g α ≤ |g α| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg]
        exact mul_le_of_le_one_left (abs_nonneg _) hb1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, Real.abs_exp]
      exact (mul_le_of_le_one_left (by positivity) h1).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) (abs_nonneg _))
    · have h1 : HasDerivAt (fun b : ℝ => -b * g α) (-g α) b := by
        simpa using (hasDerivAt_id' b).neg.mul_const (g α)
      exact h1.exp.const_mul (Real.sin α / 2)

/-- **Closed form and small-b limit of the orientation-averaged helium-3 signal.** In the
anisotropic diffusion model of the helium-3 signal in acinar airways, with $D_L > D_T > 0$, for
every $b > 0$

$$
S(b) = S_0 \exp(-b \bar D) \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2}
  \exp\Bigl(\frac{b D_{AN}}{3}\Bigr)\, \Phi\bigl[(b D_{AN})^{1/2}\bigr]
  = S_0\, e^{-b D_T} \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \Phi\bigl[(b D_{AN})^{1/2}\bigr],
$$

where $\Phi = 1 - \operatorname{erfc}$ is the error function. Writing
$\mathrm{ADC}(b) = -\frac1b \ln\bigl(S(b)/S_0\bigr)$,

$$
\lim_{b \to 0^+} \mathrm{ADC}(b) = \bar D .
$$

Here the model is main's `anisotropicDiffusionModel D_L D_T S₀`, written `m`, with its baseline
signal $S_0 > 0$. $S(b)$ is `m.voxelSignal b`, $\bar D$ is `m.meanDiffusivity` and $D_{AN}$ is
`m.anisotropy`. erfc is main's `CondensedMatter.Diffusion.erfc`, the square root
$(\cdot)^{1/2}$ is `Real.sqrt`, and the limit $b \to 0^+$ is along `𝓝[>] 0`.

Source: as stated on the repository page `graph/roadmap/Biology/physiology/respiration/`
`mathematical-respiratory-physiology/gas-diffusion-imaging/`
`closed-form-and-limits-of-the-orientation-averaged-helium-3-signal.md`, which credits
[D. A. Yablonskiy et al., *Quantitative in vivo assessment of lung microstructure at the alveolar
level with hyperpolarized ³He diffusion MRI* (Theory, Equation 5 (the closed form with the error
function, after the averaging over $g(\alpha) = \sin\alpha/2$) and the
Discussion)][yablonskiy2002quantitative] (not read; unverified) and [A. Sukstanskii and
D. Yablonskiy, *In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical
background* (accepted author manuscript in PubMed Central; equation numbers are those of that
manuscript: Equation (2), the orientation-averaged signal in the second form displayed
above)][sukstanskii2008vivo] (not read; unverified). -/
theorem helium3_signal_closed_form_and_small_b_limit (D_L D_T S₀ : ℝ)
    (hLT : D_T < D_L) (hT : 0 < D_T) (hS₀ : 0 < S₀) (m : SignalModel D_L D_T S₀)
    (hm : m = anisotropicDiffusionModel D_L D_T S₀ hLT hT hS₀) :
    (∀ b : ℝ, 0 < b →
      m.voxelSignal b = S₀ * Real.exp (-b * m.meanDiffusivity) *
          Real.sqrt (Real.pi / (4 * b * m.anisotropy)) * Real.exp (b * m.anisotropy / 3) *
          (1 - erfc (Real.sqrt (b * m.anisotropy))) ∧
      m.voxelSignal b = S₀ * Real.exp (-b * D_T) *
          Real.sqrt (Real.pi / (4 * b * m.anisotropy)) *
          (1 - erfc (Real.sqrt (b * m.anisotropy)))) ∧
    Tendsto (fun b => -(1 / b) * Real.log (m.voxelSignal b / S₀)) (𝓝[>] 0)
      (𝓝 m.meanDiffusivity) := by
  subst hm
  have hvox : ∀ b, (anisotropicDiffusionModel D_L D_T S₀ hLT hT hS₀).voxelSignal b =
      S₀ * average D_L D_T b := fun _ => rfl
  have hmean : (anisotropicDiffusionModel D_L D_T S₀ hLT hT hS₀).meanDiffusivity =
      D_L / 3 + 2 * D_T / 3 := rfl
  have haniso : (anisotropicDiffusionModel D_L D_T S₀ hLT hT hS₀).anisotropy = D_L - D_T := rfl
  simp only [hvox, hmean, haniso]
  refine ⟨fun b hb => ⟨?_, ?_⟩, ?_⟩
  · rw [average_closed hLT hb]
    have h1 : Real.exp (-b * D_T) = Real.exp (-b * (D_L / 3 + 2 * D_T / 3)) *
        Real.exp (b * (D_L - D_T) / 3) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1]
    ring
  · rw [average_closed hLT hb]
    ring
  · obtain ⟨h0, h1⟩ := average_zero D_L D_T
    have h2 : HasDerivAt (fun b => Real.log (average D_L D_T b)) (-(D_L / 3 + 2 * D_T / 3)) 0 := by
      have := h1.log (by rw [h0]; exact one_ne_zero)
      rwa [h0, div_one] at this
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    have h4 := h3.neg
    rw [neg_neg] at h4
    refine h4.congr fun b => ?_
    rw [mul_div_cancel_left₀ _ hS₀.ne', zero_add, h0, Real.log_one, sub_zero, smul_eq_mul]
    ring

end WantedExt.Biology.HeliumSignalClosedFormWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! # Bound states of the finite square well -/

open Set Filter Topology MeasureTheory

namespace WantedExt.Physics

/-- The finite square well of depth `V₀` and half-width `a`: `V(x) = -V₀` for `|x| < a`, and
`V(x) = 0` otherwise, including at the interfaces. -/
public noncomputable def finiteSquareWellPotential (a V₀ x : ℝ) : ℝ :=
  if |x| < a then -V₀ else 0

/-- Square-integrable Schrödinger solutions, including zero, with matching first derivatives. -/
public def IsFiniteSquareWellSolution (m ħ a V₀ E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  MemLp ψ 2 volume ∧ ContDiff ℝ 1 ψ ∧
    ∀ x : ℝ, x ≠ -a → x ≠ a →
      DifferentiableAt ℝ (deriv ψ) x ∧
        (-(ħ ^ 2 / (2 * m)) : ℂ) * deriv (deriv ψ) x +
          (finiteSquareWellPotential a V₀ x : ℂ) * ψ x = (E : ℂ) * ψ x

/-- A bound state is a nonzero square-integrable Schrödinger solution. -/
public def IsFiniteSquareWellBoundState (m ħ a V₀ E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ψ ≠ 0 ∧ IsFiniteSquareWellSolution m ħ a V₀ E ψ

/-- The set of bound-state energies. -/
public def finiteSquareWellEnergies (m ħ a V₀ : ℝ) : Set ℝ :=
  {E | ∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ}

/-- The dimensionless well depth `z₀ = a √(2 m V₀) / ħ`. -/
public noncomputable def finiteSquareWellDepthPhase (m ħ a V₀ : ℝ) : ℝ :=
  a * Real.sqrt (2 * m * V₀) / ħ

/-- The dimensionless interior wave number `z(E) = a √(2 m (E + V₀)) / ħ`. -/
public noncomputable def finiteSquareWellPhase (m ħ a V₀ E : ℝ) : ℝ :=
  a * Real.sqrt (2 * m * (E + V₀)) / ħ

/-! ### Real-to-complex calculus helpers -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcont : ContinuousAt Complex.ofReal f' := Complex.continuous_ofReal.continuousAt
  refine (hcont.tendsto.comp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [Function.comp_apply, Complex.real_smul]

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).re) f'.re x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcont : ContinuousAt Complex.re f' := Complex.continuous_re.continuousAt
  refine (hcont.tendsto.comp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [Function.comp_apply, Complex.real_smul]

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).im) f'.im x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcont : ContinuousAt Complex.im f' := Complex.continuous_im.continuousAt
  refine (hcont.tendsto.comp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [Function.comp_apply, Complex.real_smul]

private lemma hasDerivAt_ofReal_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (c * t) : ℂ)) ((c : ℂ) * (Real.exp (c * x) : ℂ)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x := by
    have hmul : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    convert hmul.exp using 1
    ring
  simpa using hasDerivAt_ofReal_comp h1

private lemma hasDerivAt_ofReal_cos_mul (k x : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (k * t) : ℂ)) (-(k : ℂ) * (Real.sin (k * x) : ℂ)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-k * Real.sin (k * x)) x := by
    have hmul : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    convert hmul.cos using 1
    ring
  simpa using hasDerivAt_ofReal_comp h1

private lemma hasDerivAt_ofReal_sin_mul (k x : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sin (k * t) : ℂ)) ((k : ℂ) * (Real.cos (k * x) : ℂ)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (k * t)) (k * Real.cos (k * x)) x := by
    have hmul : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    convert hmul.sin using 1
    ring
  simpa using hasDerivAt_ofReal_comp h1

/-! ### Constant-coefficient 1D ODE solvers on open intervals -/

private lemma ode_const_on_open_convex {f : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  refine hc.is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) hx hy
  rw [fderivWithin_of_isOpen hs hz, (hd z hz).hasFDerivAt.fderiv]
  simp

private lemma ode_exp_general {ψ : ℝ → ℂ} {s : Set ℝ} {κ : ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (hκ : 0 < κ) (hC1 : ContDiff ℝ 1 ψ)
    (hode : ∀ x ∈ s, DifferentiableAt ℝ (deriv ψ) x ∧ deriv (deriv ψ) x = ((κ ^ 2 : ℝ) : ℂ) * ψ x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) :
    ∃ A B : ℂ, ∀ x ∈ s,
      ψ x = A * (Real.exp (κ * x) : ℂ) + B * (Real.exp (-κ * x) : ℂ) ∧
      deriv ψ x = A * (κ : ℂ) * (Real.exp (κ * x) : ℂ) - B * (κ : ℂ) * (Real.exp (-κ * x) : ℂ) := by
  have hdiff : ∀ x, HasDerivAt ψ (deriv ψ x) x :=
    fun x => (hC1.differentiable one_ne_zero x).hasDerivAt
  let F : ℝ → ℂ := fun x => (Real.exp (-κ * x) : ℂ) * (deriv ψ x + (κ : ℂ) * ψ x)
  let G : ℝ → ℂ := fun x => (Real.exp (κ * x) : ℂ) * ((κ : ℂ) * ψ x - deriv ψ x)
  have hF : ∀ x ∈ s, HasDerivAt F 0 x := by
    intro x hx
    have h2 : HasDerivAt (deriv ψ) (((κ ^ 2 : ℝ) : ℂ) * ψ x) x := by
      rw [← (hode x hx).2]
      exact (hode x hx).1.hasDerivAt
    have hsum := h2.add ((hdiff x).const_mul (κ : ℂ))
    have hprod := (hasDerivAt_ofReal_exp_mul (-κ) x).mul hsum
    convert hprod using 1
    simp only [Pi.add_apply]
    push_cast
    ring
  have hG : ∀ x ∈ s, HasDerivAt G 0 x := by
    intro x hx
    have h2 : HasDerivAt (deriv ψ) (((κ ^ 2 : ℝ) : ℂ) * ψ x) x := by
      rw [← (hode x hx).2]
      exact (hode x hx).1.hasDerivAt
    have hsub := ((hdiff x).const_mul (κ : ℂ)).sub h2
    have hprod := (hasDerivAt_ofReal_exp_mul κ x).mul hsub
    convert hprod using 1
    simp only [Pi.sub_apply]
    push_cast
    ring
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  refine ⟨F x₀ / (2 * (κ : ℂ)), G x₀ / (2 * (κ : ℂ)), fun x hx => ?_⟩
  have hFx : F x = F x₀ := ode_const_on_open_convex hs hc hF hx hx₀
  have hGx : G x = G x₀ := ode_const_on_open_convex hs hc hG hx hx₀
  have hexp_mul : (Real.exp (κ * x) : ℂ) * (Real.exp (-κ * x) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have h1 : F x / (2 * (κ : ℂ)) * (Real.exp (κ * x) : ℂ) =
      (deriv ψ x + (κ : ℂ) * ψ x) / (2 * (κ : ℂ)) := by
    simp only [F]
    calc
      (Real.exp (-κ * x) : ℂ) * (deriv ψ x + (κ : ℂ) * ψ x) / (2 * (κ : ℂ)) *
          (Real.exp (κ * x) : ℂ)
          = ((Real.exp (κ * x) : ℂ) * (Real.exp (-κ * x) : ℂ)) *
              (deriv ψ x + (κ : ℂ) * ψ x) / (2 * (κ : ℂ)) := by ring
      _ = (deriv ψ x + (κ : ℂ) * ψ x) / (2 * (κ : ℂ)) := by rw [hexp_mul, one_mul]
  have h2 : G x / (2 * (κ : ℂ)) * (Real.exp (-κ * x) : ℂ) =
      ((κ : ℂ) * ψ x - deriv ψ x) / (2 * (κ : ℂ)) := by
    simp only [G]
    calc
      (Real.exp (κ * x) : ℂ) * ((κ : ℂ) * ψ x - deriv ψ x) / (2 * (κ : ℂ)) *
          (Real.exp (-κ * x) : ℂ)
          = ((Real.exp (κ * x) : ℂ) * (Real.exp (-κ * x) : ℂ)) *
              ((κ : ℂ) * ψ x - deriv ψ x) / (2 * (κ : ℂ)) := by ring
      _ = ((κ : ℂ) * ψ x - deriv ψ x) / (2 * (κ : ℂ)) := by rw [hexp_mul, one_mul]
  constructor
  · rw [← hFx, ← hGx, h1, h2]
    field_simp [hκc]
    ring
  · rw [← hFx, ← hGx,
      show F x / (2 * (κ : ℂ)) * (κ : ℂ) * (Real.exp (κ * x) : ℂ) =
        (κ : ℂ) * (F x / (2 * (κ : ℂ)) * (Real.exp (κ * x) : ℂ)) by ring,
      show G x / (2 * (κ : ℂ)) * (κ : ℂ) * (Real.exp (-κ * x) : ℂ) =
        (κ : ℂ) * (G x / (2 * (κ : ℂ)) * (Real.exp (-κ * x) : ℂ)) by ring,
      h1, h2]
    field_simp [hκc]
    ring

private lemma ode_harm_general {ψ : ℝ → ℂ} {s : Set ℝ} {k : ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (hk : 0 < k) (hC1 : ContDiff ℝ 1 ψ)
    (hode : ∀ x ∈ s, DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x = -((k ^ 2 : ℝ) : ℂ) * ψ x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) :
    ∃ C D : ℂ, ∀ x ∈ s,
      ψ x = C * (Real.cos (k * x) : ℂ) + D * (Real.sin (k * x) : ℂ) ∧
      deriv ψ x = -C * (k : ℂ) * (Real.sin (k * x) : ℂ) + D * (k : ℂ) * (Real.cos (k * x) : ℂ) := by
  have hdiff : ∀ x, HasDerivAt ψ (deriv ψ x) x :=
    fun x => (hC1.differentiable one_ne_zero x).hasDerivAt
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let F : ℝ → ℂ := fun x =>
    ψ x * (Real.cos (k * x) : ℂ) - deriv ψ x / (k : ℂ) * (Real.sin (k * x) : ℂ)
  let G : ℝ → ℂ := fun x =>
    ψ x * (Real.sin (k * x) : ℂ) + deriv ψ x / (k : ℂ) * (Real.cos (k * x) : ℂ)
  have hF : ∀ x ∈ s, HasDerivAt F 0 x := by
    intro x hx
    have h2 : HasDerivAt (deriv ψ) (-((k ^ 2 : ℝ) : ℂ) * ψ x) x := by
      rw [← (hode x hx).2]
      exact (hode x hx).1.hasDerivAt
    have h1 := (hdiff x).mul (hasDerivAt_ofReal_cos_mul k x)
    have h3 := (h2.div_const (k : ℂ)).mul (hasDerivAt_ofReal_sin_mul k x)
    convert h1.sub h3 using 1
    push_cast
    field_simp [hkc]
    ring
  have hG : ∀ x ∈ s, HasDerivAt G 0 x := by
    intro x hx
    have h2 : HasDerivAt (deriv ψ) (-((k ^ 2 : ℝ) : ℂ) * ψ x) x := by
      rw [← (hode x hx).2]
      exact (hode x hx).1.hasDerivAt
    have h1 := (hdiff x).mul (hasDerivAt_ofReal_sin_mul k x)
    have h3 := (h2.div_const (k : ℂ)).mul (hasDerivAt_ofReal_cos_mul k x)
    convert h1.add h3 using 1
    push_cast
    field_simp [hkc]
    ring
  refine ⟨F x₀, G x₀, fun x hx => ?_⟩
  have hFx : F x = F x₀ := ode_const_on_open_convex hs hc hF hx hx₀
  have hGx : G x = G x₀ := ode_const_on_open_convex hs hc hG hx hx₀
  have htrig : (Real.cos (k * x) : ℂ) ^ 2 + (Real.sin (k * x) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  constructor
  · rw [← hFx, ← hGx]
    simp only [F, G]
    linear_combination -ψ x * htrig
  · rw [← hFx, ← hGx]
    simp only [F, G]
    field_simp [hkc]
    linear_combination -deriv ψ x * htrig

private lemma ode_linear_general {ψ : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (hC1 : ContDiff ℝ 1 ψ)
    (hode : ∀ x ∈ s, DifferentiableAt ℝ (deriv ψ) x ∧ deriv (deriv ψ) x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) :
    ∃ A B : ℂ, ∀ x ∈ s, ψ x = A * (x : ℂ) + B := by
  have hdiff : ∀ x, HasDerivAt ψ (deriv ψ x) x :=
    fun x => (hC1.differentiable one_ne_zero x).hasDerivAt
  have hd_const : ∀ x ∈ s, deriv ψ x = deriv ψ x₀ := fun x hx =>
    ode_const_on_open_convex hs hc (fun z hz => by
      rw [← (hode z hz).2]
      exact (hode z hz).1.hasDerivAt) hx hx₀
  let G : ℝ → ℂ := fun x => ψ x - deriv ψ x₀ * (x : ℂ)
  have hG : ∀ x ∈ s, HasDerivAt G 0 x := by
    intro x hx
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
      simpa using hasDerivAt_ofReal_comp (hasDerivAt_id x)
    have h1 := (hdiff x).sub (hcast.const_mul (deriv ψ x₀))
    convert h1 using 1
    rw [hd_const x hx]
    ring
  refine ⟨deriv ψ x₀, G x₀, fun x hx => ?_⟩
  have hGx : G x = G x₀ := ode_const_on_open_convex hs hc hG hx hx₀
  linear_combination hGx

/-! ### L² non-integrability lemmas for unbounded / oscillatory tails -/

private lemma integrable_norm_sq_of_memLp {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) :
    Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume := by
  have h := hψ.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using h

private lemma not_integrableOn_const_pos_Ioi (a c : ℝ) (hc : 0 < c) :
    ¬ IntegrableOn (fun _ : ℝ => c) (Ioi a) volume := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfin
  have hval : (∫⁻ _ in Ioi a, ENNReal.ofReal ‖c‖) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by simpa [abs_of_pos hc] using hc)).ne']
  exact hfin.ne hval

private lemma not_integrableOn_const_pos_Iio (a c : ℝ) (hc : 0 < c) :
    ¬ IntegrableOn (fun _ : ℝ => c) (Iio a) volume := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfin
  have hval : (∫⁻ _ in Iio a, ENNReal.ofReal ‖c‖) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Iio,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by simpa [abs_of_pos hc] using hc)).ne']
  exact hfin.ne hval

private lemma exp_tail_zero_right {ψ : ℝ → ℂ} {a κ : ℝ} {A B : ℂ} (hκ : 0 < κ)
    (hψ : MemLp ψ 2 volume)
    (hEq : ∀ x ∈ Ioi a, ψ x = A * (Real.exp (κ * x) : ℂ) + B * (Real.exp (-κ * x) : ℂ)) :
    A = 0 := by
  by_contra hA
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have htend1 : Tendsto (fun x : ℝ => ‖A‖ * Real.exp (κ * x)) atTop atTop :=
    Tendsto.const_mul_atTop hApos (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hκ tendsto_id))
  have htend2 : Tendsto (fun x : ℝ => ‖B‖ * Real.exp (-κ * x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-κ * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id)
    simpa using h0.const_mul ‖B‖
  have hge1 : ∀ᶠ x : ℝ in atTop, 2 ≤ ‖A‖ * Real.exp (κ * x) :=
    htend1.eventually (eventually_ge_atTop 2)
  have hle1 : ∀ᶠ x : ℝ in atTop, ‖B‖ * Real.exp (-κ * x) ≤ 1 :=
    htend2.eventually (Iic_mem_nhds one_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hge1.and (hle1.and (eventually_gt_atTop a)))
  have hint : IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Ioi M) volume :=
    (integrable_norm_sq_of_memLp hψ).integrableOn
  have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi M) volume := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨h1, h2, h3⟩ := hM x (le_of_lt hx)
    rw [hEq x h3, Real.norm_of_nonneg zero_le_one]
    have hlow : 1 ≤ ‖A * (Real.exp (κ * x) : ℂ) + B * (Real.exp (-κ * x) : ℂ)‖ := by
      have htri := norm_sub_norm_le (A * (Real.exp (κ * x) : ℂ)) (-(B * (Real.exp (-κ * x) : ℂ)))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at htri
      linarith
    nlinarith
  exact not_integrableOn_const_pos_Ioi M 1 one_pos hdom

private lemma exp_tail_zero_left {ψ : ℝ → ℂ} {a κ : ℝ} {A B : ℂ} (hκ : 0 < κ)
    (hψ : MemLp ψ 2 volume)
    (hEq : ∀ x ∈ Iio (-a), ψ x = A * (Real.exp (κ * x) : ℂ) + B * (Real.exp (-κ * x) : ℂ)) :
    B = 0 := by
  let ψ' : ℝ → ℂ := fun x => ψ (-x)
  have hψ' : MemLp ψ' 2 volume :=
    hψ.comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine exp_tail_zero_right (ψ := ψ') (a := a) (κ := κ) (A := B) (B := A) hκ hψ' ?_
  intro x hx
  have hneg : -x ∈ Iio (-a) := by simpa using neg_lt_neg hx
  simpa [ψ', mul_neg, neg_mul, add_comm] using hEq (-x) hneg

private lemma linear_tail_zero_right {ψ : ℝ → ℂ} {a : ℝ} {A B : ℂ} (hψ : MemLp ψ 2 volume)
    (hEq : ∀ x ∈ Ioi a, ψ x = A * (x : ℂ) + B) :
    A = 0 ∧ B = 0 := by
  have hA : A = 0 := by
    by_contra hAne
    have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have htend : Tendsto (fun x : ℝ => ‖A‖ * x) atTop atTop :=
      Tendsto.const_mul_atTop hApos tendsto_id
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((htend.eventually (eventually_ge_atTop (‖B‖ + 1))).and
        ((eventually_gt_atTop a).and (eventually_ge_atTop (0 : ℝ))))
    have hint : IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Ioi M) volume :=
      (integrable_norm_sq_of_memLp hψ).integrableOn
    have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi M) volume := by
      refine hint.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨h1, h2, h3⟩ := hM x (le_of_lt hx)
      rw [hEq x h2, Real.norm_of_nonneg zero_le_one]
      have hlow : 1 ≤ ‖A * (x : ℂ) + B‖ := by
        have htri := norm_sub_norm_le (A * (x : ℂ)) (-B)
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h3] at htri
        linarith
      nlinarith
    exact not_integrableOn_const_pos_Ioi M 1 one_pos hdom
  subst hA
  refine ⟨rfl, ?_⟩
  by_contra hB
  have hBpos : 0 < ‖B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB)
  have hint : IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Ioi a) volume :=
    (integrable_norm_sq_of_memLp hψ).integrableOn
  have hconst : IntegrableOn (fun _ : ℝ => ‖B‖ ^ 2) (Ioi a) volume :=
    hint.congr_fun (fun x hx => by simp [hEq x hx]) measurableSet_Ioi
  exact not_integrableOn_const_pos_Ioi a (‖B‖ ^ 2) hBpos hconst

private lemma harm_tail_zero_right {ψ : ℝ → ℂ} {a q : ℝ} {C D : ℂ} (hq : 0 < q)
    (hψ : MemLp ψ 2 volume)
    (hEq : ∀ x ∈ Ioi a, ψ x = C * (Real.cos (q * x) : ℂ) + D * (Real.sin (q * x) : ℂ)) :
    C = 0 ∧ D = 0 := by
  have hint1 : IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Ioi a) volume :=
    (integrable_norm_sq_of_memLp hψ).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ => ‖ψ (x + Real.pi / (2 * q))‖ ^ 2) (Ioi a) volume := by
    have hshift : Integrable (fun x : ℝ => ‖ψ (x + Real.pi / (2 * q))‖ ^ 2) volume :=
      (integrable_norm_sq_of_memLp hψ).comp_add_right (Real.pi / (2 * q))
    exact hshift.integrableOn
  have hsum : IntegrableOn (fun _ : ℝ => ‖C‖ ^ 2 + ‖D‖ ^ 2) (Ioi a) volume := by
    refine (hint1.add hint2).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : x + Real.pi / (2 * q) ∈ Ioi a := by
      have hpos : 0 < Real.pi / (2 * q) := by positivity
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
    dsimp only [Pi.add_apply]
    rw [hEq x hx, hEq (x + Real.pi / (2 * q)) hx']
    have harg : q * (x + Real.pi / (2 * q)) = q * x + Real.pi / 2 := by
      field_simp [hq.ne']
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg,
      Complex.neg_re, Complex.neg_im]
    have htrig := Real.cos_sq_add_sin_sq (q * x)
    linear_combination (C.re ^ 2 + C.im ^ 2 + D.re ^ 2 + D.im ^ 2) * htrig
  have hzero : ‖C‖ ^ 2 + ‖D‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖C‖ ^ 2 + ‖D‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hne)
    exact not_integrableOn_const_pos_Ioi a (‖C‖ ^ 2 + ‖D‖ ^ 2) hpos hsum
  have hC0 : ‖C‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖C‖, sq_nonneg ‖D‖])
  have hD0 : ‖D‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖C‖, sq_nonneg ‖D‖])
  exact ⟨norm_eq_zero.mp hC0, norm_eq_zero.mp hD0⟩

/-! ### Energy bounds: every bound state satisfies `-V₀ < E < 0` -/

private lemma schrodinger_eq_mul {m ħ a V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {ψ : ℝ → ℂ} (hsol : IsFiniteSquareWellSolution m ħ a V₀ E ψ)
    {x : ℝ} (hx1 : x ≠ -a) (hx2 : x ≠ a) :
    DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x =
        (((2 * m / ħ ^ 2) * (finiteSquareWellPotential a V₀ x - E) : ℝ) : ℂ) * ψ x := by
  obtain ⟨hd, heq⟩ := hsol.2.2 x hx1 hx2
  refine ⟨hd, ?_⟩
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  push_cast at heq ⊢
  field_simp [hħc, hmc] at heq ⊢
  linear_combination -heq

private lemma solution_exterior_neg {m ħ a V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a)
    (hE : E < 0) {ψ : ℝ → ℂ} (hsol : IsFiniteSquareWellSolution m ħ a V₀ E ψ) :
    let κ : ℝ := Real.sqrt (-2 * m * E) / ħ
    (∀ x : ℝ, a ≤ x → ψ x = ψ a * (Real.exp (-κ * (x - a)) : ℂ)) ∧
    (∀ x : ℝ, x ≤ -a → ψ x = ψ (-a) * (Real.exp (κ * (x + a)) : ℂ)) ∧
    deriv ψ a = -(κ : ℂ) * ψ a ∧
    deriv ψ (-a) = (κ : ℂ) * ψ (-a) := by
  intro κ
  have hκ_pos : 0 < κ := by
    simp only [κ]
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hħ
  have hκ_sq : κ ^ 2 = (2 * m / ħ ^ 2) * (0 - E) := by
    simp only [κ]
    rw [div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp [hħ.ne']
    ring
  have hode_right : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x = ((κ ^ 2 : ℝ) : ℂ) * ψ x := by
    intro x hx
    have hx1 : x ≠ -a := by linarith [mem_Ioi.mp hx]
    have hx2 : x ≠ a := (mem_Ioi.mp hx).ne'
    have hpot : finiteSquareWellPotential a V₀ x = 0 := by
      have hnot : ¬ |x| < a := by
        rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]
        linarith [mem_Ioi.mp hx]
      simp [finiteSquareWellPotential, hnot]
    have h := schrodinger_eq_mul hm hħ hsol hx1 hx2
    rw [hpot, ← hκ_sq] at h
    exact h
  have hode_left : ∀ x ∈ Iio (-a), DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x = ((κ ^ 2 : ℝ) : ℂ) * ψ x := by
    intro x hx
    have hx1 : x ≠ -a := (mem_Iio.mp hx).ne
    have hx2 : x ≠ a := by linarith [mem_Iio.mp hx]
    have hpot : finiteSquareWellPotential a V₀ x = 0 := by
      have hnot : ¬ |x| < a := by
        rw [abs_of_neg (by linarith [mem_Iio.mp hx])]
        linarith [mem_Iio.mp hx]
      simp [finiteSquareWellPotential, hnot]
    have h := schrodinger_eq_mul hm hħ hsol hx1 hx2
    rw [hpot, ← hκ_sq] at h
    exact h
  obtain ⟨AR, BR, hR⟩ := ode_exp_general isOpen_Ioi (convex_Ioi a) hκ_pos hsol.2.1 hode_right
    (mem_Ioi.mpr (by linarith : a < a + 1))
  have hAR : AR = 0 := exp_tail_zero_right hκ_pos hsol.1 (fun x hx => (hR x hx).1)
  subst hAR
  obtain ⟨AL, BL, hL⟩ := ode_exp_general isOpen_Iio (convex_Iio (-a)) hκ_pos hsol.2.1 hode_left
    (mem_Iio.mpr (by linarith : -a - 1 < -a))
  have hBL : BL = 0 := exp_tail_zero_left hκ_pos hsol.1 (fun x hx => (hL x hx).1)
  subst hBL
  have hcontψ : Continuous ψ := hsol.2.1.continuous
  have hcontd : Continuous (deriv ψ) := hsol.2.1.continuous_deriv le_rfl
  have hR_Ici : ∀ x ∈ Ici a, ψ x = BR * (Real.exp (-κ * x) : ℂ) ∧
      deriv ψ x = -BR * (κ : ℂ) * (Real.exp (-κ * x) : ℂ) := by
    have hcl : Ici a ⊆ closure (Ioi a) := by rw [closure_Ioi]
    have h1 : EqOn ψ (fun x => BR * (Real.exp (-κ * x) : ℂ)) (Ici a) :=
      EqOn.of_subset_closure (fun x hx => by simpa using (hR x hx).1) hcontψ.continuousOn
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
        Ioi_subset_Ici_self hcl
    have h2 : EqOn (deriv ψ) (fun x => -BR * (κ : ℂ) * (Real.exp (-κ * x) : ℂ)) (Ici a) :=
      EqOn.of_subset_closure (fun x hx => by simpa using (hR x hx).2) hcontd.continuousOn
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
        Ioi_subset_Ici_self hcl
    exact fun x hx => ⟨h1 hx, h2 hx⟩
  have hL_Iic : ∀ x ∈ Iic (-a), ψ x = AL * (Real.exp (κ * x) : ℂ) ∧
      deriv ψ x = AL * (κ : ℂ) * (Real.exp (κ * x) : ℂ) := by
    have hcl : Iic (-a) ⊆ closure (Iio (-a)) := by rw [closure_Iio]
    have h1 : EqOn ψ (fun x => AL * (Real.exp (κ * x) : ℂ)) (Iic (-a)) :=
      EqOn.of_subset_closure (fun x hx => by simpa using (hL x hx).1) hcontψ.continuousOn
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
        Iio_subset_Iic_self hcl
    have h2 : EqOn (deriv ψ) (fun x => AL * (κ : ℂ) * (Real.exp (κ * x) : ℂ)) (Iic (-a)) :=
      EqOn.of_subset_closure (fun x hx => by simpa using (hL x hx).2) hcontd.continuousOn
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
        Iio_subset_Iic_self hcl
    exact fun x hx => ⟨h1 hx, h2 hx⟩
  have hψa := (hR_Ici a self_mem_Ici).1
  have hda := (hR_Ici a self_mem_Ici).2
  have hψma := (hL_Iic (-a) self_mem_Iic).1
  have hdma := (hL_Iic (-a) self_mem_Iic).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [(hR_Ici x hx).1, hψa, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  · intro x hx
    rw [(hL_Iic x hx).1, hψma, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  · rw [hda, hψa]; ring
  · rw [hdma, hψma]; ring

private lemma real_solution_zero_of_le_neg_V0 {a α κ : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hκ : 0 < κ)
    {u : ℝ → ℝ} (hC1 : ContDiff ℝ 1 u)
    (hode : ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ (deriv u) x ∧ deriv (deriv u) x = α * u x)
    (hbcR : deriv u a = -κ * u a) (hbcL : deriv u (-a) = κ * u (-a)) :
    ∀ x ∈ Icc (-a) a, u x = 0 := by
  let g : ℝ → ℝ := fun x => u x * deriv u x
  have hg_cont : ContinuousOn g (Icc (-a) a) :=
    (hC1.continuous.mul (hC1.continuous_deriv le_rfl)).continuousOn
  have hg_deriv : ∀ x ∈ Ioo (-a) a,
      HasDerivAt g (deriv u x ^ 2 + α * u x ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt u (deriv u x) x := (hC1.differentiable one_ne_zero x).hasDerivAt
    have h2 : HasDerivAt (deriv u) (α * u x) x := by
      rw [← (hode x hx).2]
      exact (hode x hx).1.hasDerivAt
    convert h1.mul h2 using 1
    ring
  have hg_mono : MonotoneOn g (Icc (-a) a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-a) a) hg_cont
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hg_deriv x hx).deriv]
        positivity)
  have hga : g a ≤ 0 := by
    simp only [g, hbcR]
    nlinarith [sq_nonneg (u a)]
  have hgma : 0 ≤ g (-a) := by
    simp only [g, hbcL]
    nlinarith [sq_nonneg (u (-a))]
  have hg_le : g (-a) ≤ g a := hg_mono (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hg_zero : ∀ x ∈ Icc (-a) a, g x = 0 := fun x hx => by
    have h1 := hg_mono (left_mem_Icc.mpr (by linarith)) hx hx.1
    have h2 := hg_mono hx (right_mem_Icc.mpr (by linarith)) hx.2
    linarith
  have hdu_zero : ∀ x ∈ Ioo (-a) a, deriv u x = 0 := by
    intro x hx
    have hdg0 : HasDerivAt g 0 x := by
      have hEq : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hg_zero y (Ioo_subset_Icc_self hy)
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
    have heq := (hg_deriv x hx).unique hdg0
    nlinarith [sq_nonneg (deriv u x), sq_nonneg (u x)]
  have hua : u a = 0 := by
    have h0 := hg_zero a (right_mem_Icc.mpr (by linarith))
    simp only [g, hbcR] at h0
    have hsq : u a ^ 2 = 0 := by nlinarith [sq_nonneg (u a)]
    exact sq_eq_zero_iff.mp hsq
  have hu_const_open : ∀ x ∈ Ioo (-a) a, u x = u 0 := fun x hx =>
    (convex_Ioo (-a) a).is_const_of_fderivWithin_eq_zero
      (fun z _ => (hC1.differentiable one_ne_zero z).differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz,
          (hC1.differentiable one_ne_zero z).hasDerivAt.hasFDerivAt.fderiv, hdu_zero z hz]
        simp) hx ⟨by linarith, ha⟩
  have hu_const : EqOn u (fun _ => u 0) (Icc (-a) a) :=
    EqOn.of_subset_closure hu_const_open hC1.continuous.continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
  have hu0 : u 0 = 0 := by
    have := hu_const (right_mem_Icc.mpr (by linarith))
    linarith
  intro x hx
  rw [hu_const hx, hu0]

private lemma energy_bounds_of_boundState {m ħ a V₀ E : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hV₀ : 0 < V₀)
    {ψ : ℝ → ℂ} (hbd : IsFiniteSquareWellBoundState m ħ a V₀ E ψ) :
    E ∈ Ioo (-V₀) 0 := by
  obtain ⟨hne, hsol⟩ := hbd
  have hcontψ : Continuous ψ := hsol.2.1.continuous
  have hcontd : Continuous (deriv ψ) := hsol.2.1.continuous_deriv le_rfl
  constructor
  · by_contra hle
    push Not at hle
    have hEneg : E < 0 := by linarith
    obtain ⟨hR, hL, hda, hdma⟩ := solution_exterior_neg hm hħ ha hEneg hsol
    let κ : ℝ := Real.sqrt (-2 * m * E) / ħ
    have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hħ
    let α : ℝ := (2 * m / ħ ^ 2) * (-V₀ - E)
    have hα : 0 ≤ α := by
      simp only [α]
      have : 0 ≤ -V₀ - E := by linarith
      positivity
    have hreC1 : ContDiff ℝ 1 (fun x => (ψ x).re) :=
      Complex.reCLM.contDiff.comp hsol.2.1
    have himC1 : ContDiff ℝ 1 (fun x => (ψ x).im) :=
      Complex.imCLM.contDiff.comp hsol.2.1
    have hre_d : ∀ x, deriv (fun t => (ψ t).re) x = (deriv ψ x).re := fun x =>
      (hasDerivAt_re_comp (hsol.2.1.differentiable one_ne_zero x).hasDerivAt).deriv
    have him_d : ∀ x, deriv (fun t => (ψ t).im) x = (deriv ψ x).im := fun x =>
      (hasDerivAt_im_comp (hsol.2.1.differentiable one_ne_zero x).hasDerivAt).deriv
    have hre_ode : ∀ x ∈ Ioo (-a) a,
        DifferentiableAt ℝ (deriv (fun t => (ψ t).re)) x ∧
        deriv (deriv (fun t => (ψ t).re)) x = α * (ψ x).re := by
      intro x hx
      have hx1 : x ≠ -a := (mem_Ioo.mp hx).1.ne'
      have hx2 : x ≠ a := (mem_Ioo.mp hx).2.ne
      have hpot : finiteSquareWellPotential a V₀ x = -V₀ := by
        simp [finiteSquareWellPotential, abs_lt.mpr (mem_Ioo.mp hx)]
      have h := schrodinger_eq_mul hm hħ hsol hx1 hx2
      rw [hpot] at h
      have h2 := hasDerivAt_re_comp h.1.hasDerivAt
      have hfn : (fun t => (deriv ψ t).re) = deriv (fun t => (ψ t).re) :=
        funext fun t => (hre_d t).symm
      rw [hfn] at h2
      refine ⟨h2.differentiableAt, ?_⟩
      rw [h2.deriv, h.2]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, α]
    have him_ode : ∀ x ∈ Ioo (-a) a,
        DifferentiableAt ℝ (deriv (fun t => (ψ t).im)) x ∧
        deriv (deriv (fun t => (ψ t).im)) x = α * (ψ x).im := by
      intro x hx
      have hx1 : x ≠ -a := (mem_Ioo.mp hx).1.ne'
      have hx2 : x ≠ a := (mem_Ioo.mp hx).2.ne
      have hpot : finiteSquareWellPotential a V₀ x = -V₀ := by
        simp [finiteSquareWellPotential, abs_lt.mpr (mem_Ioo.mp hx)]
      have h := schrodinger_eq_mul hm hħ hsol hx1 hx2
      rw [hpot] at h
      have h2 := hasDerivAt_im_comp h.1.hasDerivAt
      have hfn : (fun t => (deriv ψ t).im) = deriv (fun t => (ψ t).im) :=
        funext fun t => (him_d t).symm
      rw [hfn] at h2
      refine ⟨h2.differentiableAt, ?_⟩
      rw [h2.deriv, h.2]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, α]
    have hre0 := real_solution_zero_of_le_neg_V0 ha hα hκ_pos hreC1 hre_ode
      (by rw [hre_d, hda]; simp [κ]) (by rw [hre_d, hdma]; simp [κ])
    have him0 := real_solution_zero_of_le_neg_V0 ha hα hκ_pos himC1 him_ode
      (by rw [him_d, hda]; simp [κ]) (by rw [him_d, hdma]; simp [κ])
    have hψ0 : ∀ x ∈ Icc (-a) a, ψ x = 0 := fun x hx =>
      Complex.ext (hre0 x hx) (him0 x hx)
    apply hne
    funext x
    simp only [Pi.zero_apply]
    by_cases h1 : a ≤ x
    · rw [hR x h1, hψ0 a (right_mem_Icc.mpr (by linarith)), zero_mul]
    · by_cases h2 : x ≤ -a
      · rw [hL x h2, hψ0 (-a) (left_mem_Icc.mpr (by linarith)), zero_mul]
      · exact hψ0 x ⟨by linarith, by linarith⟩
  · by_contra hge
    push Not at hge
    have hψ_right0 : ∀ x ∈ Ioi a, ψ x = 0 := by
      rcases hge.eq_or_lt with rfl | hEpos
      · have hode : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv ψ) x ∧ deriv (deriv ψ) x = 0 := by
          intro x hx
          have h := schrodinger_eq_mul hm hħ hsol (by linarith [mem_Ioi.mp hx]) (mem_Ioi.mp hx).ne'
          have hpot : finiteSquareWellPotential a V₀ x = 0 := by
            have hnot : ¬ |x| < a := by
              rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx]
            simp [finiteSquareWellPotential, hnot]
          rw [hpot] at h
          simpa using h
        obtain ⟨A, B, hAB⟩ := ode_linear_general isOpen_Ioi (convex_Ioi a) hsol.2.1 hode
          (mem_Ioi.mpr (by linarith : a < a + 1))
        obtain ⟨rfl, rfl⟩ := linear_tail_zero_right hsol.1 hAB
        intro x hx; simpa using hAB x hx
      · let q : ℝ := Real.sqrt (2 * m * E) / ħ
        have hq : 0 < q := div_pos (Real.sqrt_pos.mpr (by positivity)) hħ
        have hq2 : q ^ 2 = (2 * m / ħ ^ 2) * E := by
          simp only [q]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hħ.ne']
        have hode : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv ψ) x ∧
            deriv (deriv ψ) x = -((q ^ 2 : ℝ) : ℂ) * ψ x := by
          intro x hx
          have h := schrodinger_eq_mul hm hħ hsol (by linarith [mem_Ioi.mp hx]) (mem_Ioi.mp hx).ne'
          have hpot : finiteSquareWellPotential a V₀ x = 0 := by
            have hnot : ¬ |x| < a := by
              rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx]
            simp [finiteSquareWellPotential, hnot]
          rw [hpot] at h
          refine ⟨h.1, ?_⟩
          rw [h.2, hq2]; push_cast; ring
        obtain ⟨C, D, hCD⟩ := ode_harm_general isOpen_Ioi (convex_Ioi a) hq hsol.2.1 hode
          (mem_Ioi.mpr (by linarith : a < a + 1))
        obtain ⟨rfl, rfl⟩ := harm_tail_zero_right hq hsol.1 (fun x hx => (hCD x hx).1)
        intro x hx; simpa using (hCD x hx).1
    have hψ_left0 : ∀ x ∈ Iio (-a), ψ x = 0 := by
      let ψ' : ℝ → ℂ := fun x => ψ (-x)
      have hsol' : IsFiniteSquareWellSolution m ħ a V₀ E ψ' := by
        refine ⟨hsol.1.comp_measurePreserving (Measure.measurePreserving_neg volume),
          hsol.2.1.comp contDiff_neg, fun x hx1 hx2 => ?_⟩
        have hneg1 : -x ≠ -a := fun h => hx2 (by linarith)
        have hneg2 : -x ≠ a := fun h => hx1 (by linarith)
        have hd1 : deriv ψ' = fun t => -deriv ψ (-t) := by
          funext t
          have h :=
            ((hsol.2.1.differentiable one_ne_zero (-t)).hasDerivAt).scomp t (hasDerivAt_neg t)
          simpa [ψ', Function.comp_def] using h.deriv
        have h := hsol.2.2 (-x) hneg1 hneg2
        have h2 : HasDerivAt (deriv ψ') (deriv (deriv ψ) (-x)) x := by
          rw [hd1]
          have hc := (h.1.hasDerivAt.scomp x (hasDerivAt_neg x)).neg
          simpa [Function.comp_def, Pi.neg_def] using hc
        refine ⟨h2.differentiableAt, ?_⟩
        rw [h2.deriv]
        have hpot : finiteSquareWellPotential a V₀ (-x) = finiteSquareWellPotential a V₀ x := by
          simp [finiteSquareWellPotential]
        simpa [ψ', hpot] using h.2
      rcases hge.eq_or_lt with rfl | hEpos
      · have hode : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv ψ') x ∧ deriv (deriv ψ') x = 0 := by
          intro x hx
          have h := schrodinger_eq_mul hm hħ hsol' (by linarith [mem_Ioi.mp hx]) (mem_Ioi.mp hx).ne'
          have hpot : finiteSquareWellPotential a V₀ x = 0 := by
            have hnot : ¬ |x| < a := by
              rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx]
            simp [finiteSquareWellPotential, hnot]
          rw [hpot] at h
          simpa using h
        obtain ⟨A, B, hAB⟩ := ode_linear_general isOpen_Ioi (convex_Ioi a) hsol'.2.1 hode
          (mem_Ioi.mpr (by linarith : a < a + 1))
        obtain ⟨rfl, rfl⟩ := linear_tail_zero_right hsol'.1 hAB
        intro x hx
        have hmx : -x ∈ Ioi a := by simpa using neg_lt_neg (mem_Iio.mp hx)
        simpa [ψ'] using hAB (-x) hmx
      · let q : ℝ := Real.sqrt (2 * m * E) / ħ
        have hq : 0 < q := div_pos (Real.sqrt_pos.mpr (by positivity)) hħ
        have hq2 : q ^ 2 = (2 * m / ħ ^ 2) * E := by
          simp only [q]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hħ.ne']
        have hode : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv ψ') x ∧
            deriv (deriv ψ') x = -((q ^ 2 : ℝ) : ℂ) * ψ' x := by
          intro x hx
          have h := schrodinger_eq_mul hm hħ hsol' (by linarith [mem_Ioi.mp hx]) (mem_Ioi.mp hx).ne'
          have hpot : finiteSquareWellPotential a V₀ x = 0 := by
            have hnot : ¬ |x| < a := by
              rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx]
            simp [finiteSquareWellPotential, hnot]
          rw [hpot] at h
          refine ⟨h.1, ?_⟩
          rw [h.2, hq2]; push_cast; ring
        obtain ⟨C, D, hCD⟩ := ode_harm_general isOpen_Ioi (convex_Ioi a) hq hsol'.2.1 hode
          (mem_Ioi.mpr (by linarith : a < a + 1))
        obtain ⟨rfl, rfl⟩ := harm_tail_zero_right hq hsol'.1 (fun x hx => (hCD x hx).1)
        intro x hx
        have hmx : -x ∈ Ioi a := by simpa using neg_lt_neg (mem_Iio.mp hx)
        simpa [ψ'] using (hCD (-x) hmx).1
    have hψa : ψ a = 0 := by
      have hcl : EqOn ψ (fun _ => (0 : ℂ)) (Ici a) :=
        EqOn.of_subset_closure hψ_right0 hcontψ.continuousOn continuousOn_const
          Ioi_subset_Ici_self (by rw [closure_Ioi])
      exact hcl self_mem_Ici
    have hda : deriv ψ a = 0 := by
      have hdR : EqOn (deriv ψ) (fun _ => (0 : ℂ)) (Ioi a) := by
        intro x hx
        have hEq : ψ =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          exact hψ_right0 y hy
        exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hEq |>.deriv
      have hcl : EqOn (deriv ψ) (fun _ => (0 : ℂ)) (Ici a) :=
        EqOn.of_subset_closure hdR hcontd.continuousOn continuousOn_const
          Ioi_subset_Ici_self (by rw [closure_Ioi])
      exact hcl self_mem_Ici
    let k : ℝ := Real.sqrt (2 * m * (E + V₀)) / ħ
    have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hħ
    have hk2 : k ^ 2 = (2 * m / ħ ^ 2) * (E + V₀) := by
      simp only [k]; rw [div_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hħ.ne']
    have hode_in : ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ (deriv ψ) x ∧
        deriv (deriv ψ) x = -((k ^ 2 : ℝ) : ℂ) * ψ x := by
      intro x hx
      have h := schrodinger_eq_mul hm hħ hsol (mem_Ioo.mp hx).1.ne' (mem_Ioo.mp hx).2.ne
      have hpot : finiteSquareWellPotential a V₀ x = -V₀ := by
        simp [finiteSquareWellPotential, abs_lt.mpr (mem_Ioo.mp hx)]
      rw [hpot] at h
      refine ⟨h.1, ?_⟩
      rw [h.2, hk2]; push_cast; ring
    obtain ⟨C, D, hCD⟩ := ode_harm_general isOpen_Ioo (convex_Ioo (-a) a) hk_pos hsol.2.1 hode_in
      (show (0 : ℝ) ∈ Ioo (-a) a by constructor <;> linarith)
    have hcl1 : EqOn ψ (fun x => C * (Real.cos (k * x) : ℂ) + D * (Real.sin (k * x) : ℂ))
        (Icc (-a) a) :=
      EqOn.of_subset_closure (fun x hx => (hCD x hx).1) hcontψ.continuousOn
        ((continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).continuousOn
        Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
    have hcl2 : EqOn (deriv ψ) (fun x => -C * (k : ℂ) * (Real.sin (k * x) : ℂ) +
        D * (k : ℂ) * (Real.cos (k * x) : ℂ)) (Icc (-a) a) :=
      EqOn.of_subset_closure (fun x hx => (hCD x hx).2) hcontd.continuousOn
        ((continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).continuousOn
        Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
    have h1 : C * (Real.cos (k * a) : ℂ) + D * (Real.sin (k * a) : ℂ) = 0 := by
      rw [← hψa]
      exact (hcl1 (right_mem_Icc.mpr (by linarith))).symm
    have h2 : -C * (k : ℂ) * (Real.sin (k * a) : ℂ) + D * (k : ℂ) * (Real.cos (k * a) : ℂ) = 0 := by
      rw [← hda]
      exact (hcl2 (right_mem_Icc.mpr (by linarith))).symm
    have htrig : (Real.cos (k * a) : ℂ) ^ 2 + (Real.sin (k * a) : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    have hC0 : C = 0 := by
      have hmul : (k : ℂ) * C = 0 := by
        linear_combination (k : ℂ) * (Real.cos (k * a) : ℂ) * h1 -
          (Real.sin (k * a) : ℂ) * h2 - (k : ℂ) * C * htrig
      exact (mul_eq_zero.mp hmul).resolve_left hkc
    have hD0 : D = 0 := by
      have hmul : (k : ℂ) * D = 0 := by
        linear_combination (k : ℂ) * (Real.sin (k * a) : ℂ) * h1 +
          (Real.cos (k * a) : ℂ) * h2 - (k : ℂ) * D * htrig
      exact (mul_eq_zero.mp hmul).resolve_left hkc
    apply hne
    funext x
    by_cases h1 : a < x
    · exact hψ_right0 x h1
    · by_cases h2 : x < -a
      · exact hψ_left0 x h2
      · rw [hcl1 ⟨by linarith, by linarith⟩, hC0, hD0]; simp

/-! ### Construction of real even and odd eigenfunctions -/

private lemma memLp_exp_neg_abs {κ : ℝ} (hκ : 0 < κ) :
    MemLp (fun x : ℝ => Real.exp (-κ * |x|)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-κ * |x|)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hpos : IntegrableOn (fun x : ℝ => ‖Real.exp (-κ * |x|)‖ ^ 2) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -(2 * κ)) (by linarith) 0
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (mem_Ioi.mp hx),
      ← Real.exp_nat_mul]
    ring_nf
  have hneg : IntegrableOn (fun x : ℝ => ‖Real.exp (-κ * |x|)‖ ^ 2) (Iic 0) volume := by
    have h := integrableOn_exp_mul_Iic (a := 2 * κ) (by linarith) 0
    refine h.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonpos (mem_Iic.mp hx),
      ← Real.exp_nat_mul]
    ring_nf
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

private lemma memLp_of_exp_decay {φ : ℝ → ℝ} {κ C : ℝ} (hκ : 0 < κ)
    (hcont : Continuous φ) (hbound : ∀ x : ℝ, |φ x| ≤ C * Real.exp (-κ * |x|)) :
    MemLp (fun x : ℝ => (φ x : ℂ)) 2 volume := by
  have hmem := (memLp_exp_neg_abs hκ).const_mul C
  refine hmem.mono' (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hbound x

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {x d : ℝ}
    (hL : HasDerivWithinAt f d (Iic x) x) (hR : HasDerivWithinAt f d (Ici x) x) :
    HasDerivAt f d x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hL.union hR

private noncomputable def evenEigenfun (a k κ x : ℝ) : ℝ :=
  if |x| ≤ a then Real.cos (k * x) else Real.cos (k * a) * Real.exp (-κ * (|x| - a))

private noncomputable def oddEigenfun (a k κ x : ℝ) : ℝ :=
  if |x| ≤ a then Real.sin (k * x)
  else if 0 ≤ x then Real.sin (k * a) * Real.exp (-κ * (x - a))
  else -Real.sin (k * a) * Real.exp (κ * (x + a))

private lemma evenEigenfun_even (a k κ : ℝ) : Function.Even (evenEigenfun a k κ) := by
  intro x
  simp [evenEigenfun, abs_neg, Real.cos_neg]

private lemma oddEigenfun_odd (a k κ : ℝ) (ha : 0 < a) : Function.Odd (oddEigenfun a k κ) := by
  intro x
  simp only [oddEigenfun, abs_neg]
  by_cases h : |x| ≤ a
  · simp [h, Real.sin_neg]
  · simp only [h, ↓reduceIte]
    have hxne : x ≠ 0 := fun h0 => h (by simp [h0, ha.le])
    by_cases hx : 0 ≤ x
    · have hnx : ¬ 0 ≤ -x := by
        have : 0 < x := lt_of_le_of_ne hx (Ne.symm hxne)
        linarith
      simp only [hx, hnx, ↓reduceIte]
      ring_nf
    · have hnx : 0 ≤ -x := by linarith
      simp only [hx, hnx, ↓reduceIte]
      ring_nf

private lemma hasDerivAt_real_cos_mul (k x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-k * Real.sin (k * x)) x := by
  have hmul : HasDerivAt (fun t : ℝ => k * t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  convert hmul.cos using 1
  ring

private lemma hasDerivAt_real_sin_mul (k x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (k * t)) (k * Real.cos (k * x)) x := by
  have hmul : HasDerivAt (fun t : ℝ => k * t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  convert hmul.sin using 1
  ring

private lemma evenEigenfun_boundState {m ħ a V₀ E : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hE : E ∈ Ioo (-V₀) 0)
    (hmatch : Real.sqrt (2 * m * (E + V₀)) / ħ * Real.sin (finiteSquareWellPhase m ħ a V₀ E) =
      Real.sqrt (-2 * m * E) / ħ * Real.cos (finiteSquareWellPhase m ħ a V₀ E)) :
    let k : ℝ := Real.sqrt (2 * m * (E + V₀)) / ħ
    let κ : ℝ := Real.sqrt (-2 * m * E) / ħ
    IsFiniteSquareWellBoundState m ħ a V₀ E (fun x => (evenEigenfun a k κ x : ℂ)) := by
  intro k κ
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.1])) hħ
  have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.2])) hħ
  have hka : k * a = finiteSquareWellPhase m ħ a V₀ E := by
    simp only [k, finiteSquareWellPhase]; ring
  rw [← hka] at hmatch
  let φ : ℝ → ℝ := evenEigenfun a k κ
  let φ' : ℝ → ℝ := fun x =>
    if |x| ≤ a then -k * Real.sin (k * x)
    else if 0 ≤ x then -κ * Real.cos (k * a) * Real.exp (-κ * (x - a))
    else κ * Real.cos (k * a) * Real.exp (κ * (x + a))
  have hderiv_φ : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    by_cases hlt : |x| < a
    · have hEq : φ =ᶠ[𝓝 x] fun t => Real.cos (k * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
        simp [φ, evenEigenfun, (abs_lt.mpr ht).le]
      have hd : HasDerivAt (fun t => Real.cos (k * t)) (-k * Real.sin (k * x)) x :=
        hasDerivAt_real_cos_mul k x
      have hφ' : φ' x = -k * Real.sin (k * x) := by simp [φ', hlt.le]
      rw [hφ']
      exact hd.congr_of_eventuallyEq hEq
    · by_cases hgt : a < |x|
      · have hxne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
        rcases lt_or_gt_of_ne hxne with hxneg | hxpos
        · have hxa : x < -a := by rw [abs_of_neg hxneg] at hgt; linarith
          have hEq : φ =ᶠ[𝓝 x] fun t => Real.cos (k * a) * Real.exp (κ * (t + a)) := by
            filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht
            have ht0 : t < 0 := by linarith [mem_Iio.mp ht]
            have hnot : ¬ |t| ≤ a := by rw [abs_of_neg ht0]; linarith [mem_Iio.mp ht]
            simp only [φ, evenEigenfun, hnot, ↓reduceIte]
            rw [abs_of_neg ht0]
            congr 2; ring
          have hd : HasDerivAt (fun t => Real.cos (k * a) * Real.exp (κ * (t + a)))
              (κ * Real.cos (k * a) * Real.exp (κ * (x + a))) x := by
            have h1 : HasDerivAt (fun t => κ * (t + a)) κ x := by
              simpa using ((hasDerivAt_id x).add_const a).const_mul κ
            convert (h1.exp.const_mul (Real.cos (k * a))) using 1
            ring
          have hφ' : φ' x = κ * Real.cos (k * a) * Real.exp (κ * (x + a)) := by
            have hnot1 : ¬ |x| ≤ a := not_le.mpr hgt
            have hnot2 : ¬ 0 ≤ x := not_le.mpr hxneg
            simp [φ', hnot1, hnot2]
          rw [hφ']
          exact hd.congr_of_eventuallyEq hEq
        · have hxa : a < x := by rw [abs_of_pos hxpos] at hgt; linarith
          have hEq : φ =ᶠ[𝓝 x] fun t => Real.cos (k * a) * Real.exp (-κ * (t - a)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hxa] with t ht
            have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
            have hnot : ¬ |t| ≤ a := by rw [abs_of_pos ht0]; linarith [mem_Ioi.mp ht]
            simp only [φ, evenEigenfun, hnot, ↓reduceIte]
            rw [abs_of_pos ht0]
          have hd : HasDerivAt (fun t => Real.cos (k * a) * Real.exp (-κ * (t - a)))
              (-κ * Real.cos (k * a) * Real.exp (-κ * (x - a))) x := by
            have h1 : HasDerivAt (fun t => -κ * (t - a)) (-κ) x := by
              simpa using ((hasDerivAt_id x).sub_const a).const_mul (-κ)
            convert (h1.exp.const_mul (Real.cos (k * a))) using 1; ring
          have hφ' : φ' x = -κ * Real.cos (k * a) * Real.exp (-κ * (x - a)) := by
            have hnot1 : ¬ |x| ≤ a := not_le.mpr hgt
            simp [φ', hnot1, hxpos.le]
          rw [hφ']
          exact hd.congr_of_eventuallyEq hEq
      · have habs : |x| = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases eq_or_eq_neg_of_abs_eq habs with hxa | hxa
        · rw [hxa]
          have hφ' : φ' a = -k * Real.sin (k * a) := by simp [φ', abs_of_pos ha]
          rw [hφ']
          refine hasDerivAt_of_left_right ?_ ?_
          · have hEq : φ =ᶠ[𝓝[Iic a] a] fun t => Real.cos (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              have : |t| ≤ a := abs_le.mpr ⟨le_of_lt (mem_Ioi.mp ht1), mem_Iic.mp ht2⟩
              simp [φ, evenEigenfun, this]
            have hd : HasDerivAt (fun t => Real.cos (k * t)) (-k * Real.sin (k * a)) a :=
              hasDerivAt_real_cos_mul k a
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, evenEigenfun, abs_of_pos ha])
          · have hEq : φ =ᶠ[𝓝[Ici a] a] fun t => Real.cos (k * a) * Real.exp (-κ * (t - a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
              by_cases hta : t = a
              · subst hta; simp [φ, evenEigenfun, abs_of_pos ha]
              · have hnot : ¬ |t| ≤ a := by
                  rw [abs_of_pos ht0]
                  exact not_le.mpr (lt_of_le_of_ne (mem_Ici.mp ht) (Ne.symm hta))
                simp only [φ, evenEigenfun, hnot, ↓reduceIte]
                rw [abs_of_pos ht0]
            have hd : HasDerivAt (fun t => Real.cos (k * a) * Real.exp (-κ * (t - a)))
                (-k * Real.sin (k * a)) a := by
              have h1 : HasDerivAt (fun t => -κ * (t - a)) (-κ) a := by
                simpa using ((hasDerivAt_id a).sub_const a).const_mul (-κ)
              convert (h1.exp.const_mul (Real.cos (k * a))) using 1
              simp only [sub_self, mul_zero, Real.exp_zero]
              linarith
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, evenEigenfun, abs_of_pos ha])
        · rw [hxa]
          have hφ' : φ' (-a) = k * Real.sin (k * a) := by
            simp [φ', abs_neg, abs_of_pos ha, Real.sin_neg]
          rw [hφ']
          refine hasDerivAt_of_left_right ?_ ?_
          · have hEq : φ =ᶠ[𝓝[Iic (-a)] (-a)]
                fun t => Real.cos (k * a) * Real.exp (κ * (t + a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : t < 0 := by linarith [mem_Iic.mp ht]
              by_cases hta : t = -a
              · subst hta; simp [φ, evenEigenfun, abs_neg, abs_of_pos ha, Real.cos_neg]
              · have hnot : ¬ |t| ≤ a := by
                  rw [abs_of_neg ht0]
                  linarith [lt_of_le_of_ne (mem_Iic.mp ht) hta]
                simp only [φ, evenEigenfun, hnot, ↓reduceIte]
                rw [abs_of_neg ht0]
                congr 2; ring
            have hd : HasDerivAt (fun t => Real.cos (k * a) * Real.exp (κ * (t + a)))
                (k * Real.sin (k * a)) (-a) := by
              have h1 : HasDerivAt (fun t => κ * (t + a)) κ (-a) := by
                simpa using ((hasDerivAt_id (-a)).add_const a).const_mul κ
              convert (h1.exp.const_mul (Real.cos (k * a))) using 1
              simp only [neg_add_cancel, mul_zero, Real.exp_zero]
              linarith
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, evenEigenfun, abs_neg, abs_of_pos ha, Real.cos_neg])
          · have hEq : φ =ᶠ[𝓝[Ici (-a)] (-a)] fun t => Real.cos (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              have : |t| ≤ a := abs_le.mpr ⟨mem_Ici.mp ht2, le_of_lt (mem_Iio.mp ht1)⟩
              simp [φ, evenEigenfun, this]
            have hd : HasDerivAt (fun t => Real.cos (k * t)) (k * Real.sin (k * a)) (-a) := by
              convert hasDerivAt_real_cos_mul k (-a) using 1
              rw [mul_neg, Real.sin_neg]; ring
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, evenEigenfun, abs_neg, abs_of_pos ha])
  have hcont_φ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hderiv_φ x).continuousAt
  have hcont_φ' : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : |x| < a
    · have hEq : φ' =ᶠ[𝓝 x] fun t => -k * Real.sin (k * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
        simp [φ', (abs_lt.mpr ht).le]
      exact (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousAt.congr hEq.symm
    · by_cases hgt : a < |x|
      · have hxne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
        rcases lt_or_gt_of_ne hxne with hxneg | hxpos
        · have hxa : x < -a := by rw [abs_of_neg hxneg] at hgt; linarith
          have hEq : φ' =ᶠ[𝓝 x] fun t => κ * Real.cos (k * a) * Real.exp (κ * (t + a)) := by
            filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht
            have ht0 : t < 0 := by linarith [mem_Iio.mp ht]
            have hnot1 : ¬ |t| ≤ a := by rw [abs_of_neg ht0]; linarith [mem_Iio.mp ht]
            have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
            simp [φ', hnot1, hnot2]
          exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_id.add continuous_const)))).continuousAt.congr hEq.symm
        · have hxa : a < x := by rw [abs_of_pos hxpos] at hgt; linarith
          have hEq : φ' =ᶠ[𝓝 x] fun t => -κ * Real.cos (k * a) * Real.exp (-κ * (t - a)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hxa] with t ht
            have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
            have hnot1 : ¬ |t| ≤ a := by rw [abs_of_pos ht0]; linarith [mem_Ioi.mp ht]
            simp [φ', hnot1, ht0.le]
          exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_id.sub continuous_const)))).continuousAt.congr hEq.symm
      · have habs : |x| = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases eq_or_eq_neg_of_abs_eq habs with hxa | hxa
        · rw [hxa, continuousAt_iff_continuous_left_right]
          constructor
          · have hEq : φ' =ᶠ[𝓝[Iic a] a] fun t => -k * Real.sin (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              simp [φ', abs_le.mpr ⟨le_of_lt (mem_Ioi.mp ht1), mem_Iic.mp ht2⟩]
            have hc : ContinuousWithinAt (fun t => -k * Real.sin (k * t)) (Iic a) a :=
              (continuous_const.mul (Real.continuous_sin.comp
                (continuous_const.mul continuous_id))).continuousWithinAt
            exact hc.congr_of_eventuallyEq hEq (by simp [φ', abs_of_pos ha])
          · have hEq : φ' =ᶠ[𝓝[Ici a] a]
                fun t => -κ * Real.cos (k * a) * Real.exp (-κ * (t - a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
              by_cases hta : t = a
              · subst hta; simp only [φ', abs_of_pos ha, le_refl, ↓reduceIte, sub_self, mul_zero,
                  Real.exp_zero, mul_one]; linarith
              · have hnot : ¬ |t| ≤ a := by
                  rw [abs_of_pos ht0]
                  exact not_le.mpr (lt_of_le_of_ne (mem_Ici.mp ht) (Ne.symm hta))
                simp [φ', hnot, ht0.le]
            have hc : ContinuousWithinAt (fun t => -κ * Real.cos (k * a) * Real.exp (-κ * (t - a)))
                (Ici a) a :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.sub continuous_const)))).continuousWithinAt
            refine hc.congr_of_eventuallyEq hEq ?_
            simp only [φ', abs_of_pos ha, le_refl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero,
              mul_one]
            linarith
        · rw [hxa, continuousAt_iff_continuous_left_right]
          constructor
          · have hEq : φ' =ᶠ[𝓝[Iic (-a)] (-a)] fun t =>
                κ * Real.cos (k * a) * Real.exp (κ * (t + a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : t < 0 := by linarith [mem_Iic.mp ht]
              by_cases hta : t = -a
              · subst hta; simp only [φ', abs_neg, abs_of_pos ha, le_refl, ↓reduceIte, mul_neg,
                  Real.sin_neg, neg_add_cancel, mul_zero, Real.exp_zero, mul_one]; linarith
              · have hnot1 : ¬ |t| ≤ a := by
                  rw [abs_of_neg ht0]; linarith [lt_of_le_of_ne (mem_Iic.mp ht) hta]
                have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
                simp [φ', hnot1, hnot2]
            have hc : ContinuousWithinAt (fun t => κ * Real.cos (k * a) * Real.exp (κ * (t + a)))
                (Iic (-a)) (-a) :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.add continuous_const)))).continuousWithinAt
            refine hc.congr_of_eventuallyEq hEq ?_
            simp only [φ', abs_neg, abs_of_pos ha, le_refl, ↓reduceIte, mul_neg, Real.sin_neg,
              neg_add_cancel, mul_zero, Real.exp_zero, mul_one]
            linarith
          · have hEq : φ' =ᶠ[𝓝[Ici (-a)] (-a)] fun t => -k * Real.sin (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              simp [φ', abs_le.mpr ⟨mem_Ici.mp ht2, le_of_lt (mem_Iio.mp ht1)⟩]
            have hc : ContinuousWithinAt (fun t => -k * Real.sin (k * t)) (Ici (-a)) (-a) :=
              (continuous_const.mul (Real.continuous_sin.comp
                (continuous_const.mul continuous_id))).continuousWithinAt
            exact hc.congr_of_eventuallyEq hEq (by simp [φ', abs_neg, abs_of_pos ha])
  have hmem : MemLp (fun x : ℝ => (φ x : ℂ)) 2 volume := by
    refine memLp_of_exp_decay hκ_pos hcont_φ (C := Real.exp (κ * a)) (fun x => ?_)
    by_cases h : |x| ≤ a
    · simp only [φ, evenEigenfun, h, ↓reduceIte]
      have h1 : |Real.cos (k * x)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : 1 ≤ Real.exp (κ * a) * Real.exp (-κ * |x|) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      exact h1.trans h2
    · simp only [φ, evenEigenfun, h, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |Real.cos (k * a)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : Real.exp (-κ * (|x| - a)) = Real.exp (κ * a) * Real.exp (-κ * |x|) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      have hexp_pos : 0 < Real.exp (κ * a) * Real.exp (-κ * |x|) := by positivity
      calc
        |Real.cos (k * a)| * (Real.exp (κ * a) * Real.exp (-κ * |x|))
            ≤ 1 * (Real.exp (κ * a) * Real.exp (-κ * |x|)) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = Real.exp (κ * a) * Real.exp (-κ * |x|) := one_mul _
  have hC1 : ContDiff ℝ 1 (fun x : ℝ => (φ x : ℂ)) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_ofReal_comp (hderiv_φ x)).differentiableAt,
      by
        have hEq : deriv (fun t : ℝ => (φ t : ℂ)) = fun t => (φ' t : ℂ) :=
          funext fun t => (hasDerivAt_ofReal_comp (hderiv_φ t)).deriv
        rw [hEq]
        exact Complex.continuous_ofReal.comp hcont_φ'⟩
  have hne : (fun x : ℝ => (φ x : ℂ)) ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [φ, evenEigenfun, ha.le] at h
  refine ⟨hne, hmem, hC1, fun x hx1 hx2 => ?_⟩
  have hderiv_eq : deriv (fun t : ℝ => (φ t : ℂ)) = fun t => (φ' t : ℂ) :=
    funext fun t => (hasDerivAt_ofReal_comp (hderiv_φ t)).deriv
  rw [hderiv_eq]
  have hk2 : k ^ 2 = 2 * m * (E + V₀) / ħ ^ 2 := by
    simp only [k]; rw [div_pow, Real.sq_sqrt (by nlinarith [hE.1])]
  have hκ2 : κ ^ 2 = -2 * m * E / ħ ^ 2 := by
    simp only [κ]; rw [div_pow, Real.sq_sqrt (by nlinarith [hE.2])]
  by_cases hlt : |x| < a
  · have hEq : (fun t : ℝ => (φ' t : ℂ)) =ᶠ[𝓝 x] fun t => ((-k * Real.sin (k * t) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
      simp [φ', (abs_lt.mpr ht).le]
    have hd2 : HasDerivAt (fun t : ℝ => ((-k * Real.sin (k * t) : ℝ) : ℂ))
        ((-(k ^ 2) * Real.cos (k * x) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun t => -k * Real.sin (k * t)) (-(k ^ 2) * Real.cos (k * x)) x := by
        convert ((hasDerivAt_real_sin_mul k x).const_mul (-k)) using 1; ring
      exact hasDerivAt_ofReal_comp h1
    have hd2' := hd2.congr_of_eventuallyEq hEq
    refine ⟨hd2'.differentiableAt, ?_⟩
    rw [hd2'.deriv]
    simp only [finiteSquareWellPotential, hlt, ↓reduceIte, evenEigenfun, hlt.le]
    rw [hk2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']
    ring
  · have hgt : a < |x| := lt_of_le_of_ne (not_lt.mp hlt) (by
      intro heq
      rcases eq_or_eq_neg_of_abs_eq heq.symm with hxa | hxa
      · exact hx2 hxa
      · exact hx1 hxa)
    have hxne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
    rcases lt_or_gt_of_ne hxne with hxneg | hxpos
    · have hxa : x < -a := by rw [abs_of_neg hxneg] at hgt; linarith
      have hEq : (fun t : ℝ => (φ' t : ℂ)) =ᶠ[𝓝 x]
          fun t => ((κ * Real.cos (k * a) * Real.exp (κ * (t + a)) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht
        have ht0 : t < 0 := by linarith [mem_Iio.mp ht]
        have hnot1 : ¬ |t| ≤ a := by rw [abs_of_neg ht0]; linarith [mem_Iio.mp ht]
        have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
        simp [φ', hnot1, hnot2]
      have hd2 : HasDerivAt (fun t : ℝ => ((κ * Real.cos (k * a) * Real.exp (κ * (t + a)) : ℝ) : ℂ))
          ((κ ^ 2 * Real.cos (k * a) * Real.exp (κ * (x + a)) : ℝ) : ℂ) x := by
        have h1 : HasDerivAt (fun t => κ * Real.cos (k * a) * Real.exp (κ * (t + a)))
            (κ ^ 2 * Real.cos (k * a) * Real.exp (κ * (x + a))) x := by
          have ha1 : HasDerivAt (fun t => κ * (t + a)) κ x := by
            simpa using ((hasDerivAt_id x).add_const a).const_mul κ
          convert (ha1.exp.const_mul (κ * Real.cos (k * a))) using 1; ring
        exact hasDerivAt_ofReal_comp h1
      have hd2' := hd2.congr_of_eventuallyEq hEq
      refine ⟨hd2'.differentiableAt, ?_⟩
      rw [hd2'.deriv]
      have hnot : ¬ |x| ≤ a := not_le.mpr hgt
      simp only [finiteSquareWellPotential, hlt, ↓reduceIte, evenEigenfun, hnot]
      rw [abs_of_neg hxneg]
      have hexp : -κ * (-x - a) = κ * (x + a) := by ring
      rw [hexp, hκ2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']
      ring
    · have hxa : a < x := by rw [abs_of_pos hxpos] at hgt; linarith
      have hEq : (fun t : ℝ => (φ' t : ℂ)) =ᶠ[𝓝 x]
          fun t => ((-κ * Real.cos (k * a) * Real.exp (-κ * (t - a)) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxa] with t ht
        have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
        have hnot1 : ¬ |t| ≤ a := by rw [abs_of_pos ht0]; linarith [mem_Ioi.mp ht]
        simp [φ', hnot1, ht0.le]
      have hd2 : HasDerivAt
          (fun t : ℝ => ((-κ * Real.cos (k * a) * Real.exp (-κ * (t - a)) : ℝ) : ℂ))
          ((κ ^ 2 * Real.cos (k * a) * Real.exp (-κ * (x - a)) : ℝ) : ℂ) x := by
        have h1 : HasDerivAt (fun t => -κ * Real.cos (k * a) * Real.exp (-κ * (t - a)))
            (κ ^ 2 * Real.cos (k * a) * Real.exp (-κ * (x - a))) x := by
          have ha1 : HasDerivAt (fun t => -κ * (t - a)) (-κ) x := by
            simpa using ((hasDerivAt_id x).sub_const a).const_mul (-κ)
          convert (ha1.exp.const_mul (-κ * Real.cos (k * a))) using 1; ring
        exact hasDerivAt_ofReal_comp h1
      have hd2' := hd2.congr_of_eventuallyEq hEq
      refine ⟨hd2'.differentiableAt, ?_⟩
      rw [hd2'.deriv]
      have hnot : ¬ |x| ≤ a := not_le.mpr hgt
      simp only [finiteSquareWellPotential, hlt, ↓reduceIte, evenEigenfun, hnot]
      rw [abs_of_pos hxpos]
      rw [hκ2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']
      ring

private lemma oddEigenfun_boundState {m ħ a V₀ E : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hE : E ∈ Ioo (-V₀) 0)
    (hmatch : Real.sqrt (2 * m * (E + V₀)) / ħ * Real.cos (finiteSquareWellPhase m ħ a V₀ E) =
      -(Real.sqrt (-2 * m * E) / ħ) * Real.sin (finiteSquareWellPhase m ħ a V₀ E)) :
    let k : ℝ := Real.sqrt (2 * m * (E + V₀)) / ħ
    let κ : ℝ := Real.sqrt (-2 * m * E) / ħ
    IsFiniteSquareWellBoundState m ħ a V₀ E (fun x => (oddEigenfun a k κ x : ℂ)) := by
  intro k κ
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.1])) hħ
  have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.2])) hħ
  have hka : k * a = finiteSquareWellPhase m ħ a V₀ E := by
    simp only [k, finiteSquareWellPhase]; ring
  rw [← hka] at hmatch
  let φ : ℝ → ℝ := oddEigenfun a k κ
  let φ' : ℝ → ℝ := fun x =>
    if |x| ≤ a then k * Real.cos (k * x)
    else if 0 ≤ x then -κ * Real.sin (k * a) * Real.exp (-κ * (x - a))
    else -κ * Real.sin (k * a) * Real.exp (κ * (x + a))
  have hderiv_φ : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    by_cases hlt : |x| < a
    · have hEq : φ =ᶠ[𝓝 x] fun t => Real.sin (k * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
        simp [φ, oddEigenfun, (abs_lt.mpr ht).le]
      have hd : HasDerivAt (fun t => Real.sin (k * t)) (k * Real.cos (k * x)) x :=
        hasDerivAt_real_sin_mul k x
      have hφ' : φ' x = k * Real.cos (k * x) := by simp [φ', hlt.le]
      rw [hφ']
      exact hd.congr_of_eventuallyEq hEq
    · by_cases hgt : a < |x|
      · have hxne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
        rcases lt_or_gt_of_ne hxne with hxneg | hxpos
        · have hxa : x < -a := by rw [abs_of_neg hxneg] at hgt; linarith
          have hEq : φ =ᶠ[𝓝 x] fun t => -Real.sin (k * a) * Real.exp (κ * (t + a)) := by
            filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht
            have ht0 : t < 0 := by linarith [mem_Iio.mp ht]
            have hnot1 : ¬ |t| ≤ a := by rw [abs_of_neg ht0]; linarith [mem_Iio.mp ht]
            have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
            simp [φ, oddEigenfun, hnot1, hnot2]
          have hd : HasDerivAt (fun t => -Real.sin (k * a) * Real.exp (κ * (t + a)))
              (-κ * Real.sin (k * a) * Real.exp (κ * (x + a))) x := by
            have h1 : HasDerivAt (fun t => κ * (t + a)) κ x := by
              simpa using ((hasDerivAt_id x).add_const a).const_mul κ
            convert (h1.exp.const_mul (-Real.sin (k * a))) using 1; ring
          have hφ' : φ' x = -κ * Real.sin (k * a) * Real.exp (κ * (x + a)) := by
            have hnot1 : ¬ |x| ≤ a := not_le.mpr hgt
            have hnot2 : ¬ 0 ≤ x := not_le.mpr hxneg
            simp [φ', hnot1, hnot2]
          rw [hφ']
          exact hd.congr_of_eventuallyEq hEq
        · have hxa : a < x := by rw [abs_of_pos hxpos] at hgt; linarith
          have hEq : φ =ᶠ[𝓝 x] fun t => Real.sin (k * a) * Real.exp (-κ * (t - a)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hxa] with t ht
            have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
            have hnot1 : ¬ |t| ≤ a := by rw [abs_of_pos ht0]; linarith [mem_Ioi.mp ht]
            simp [φ, oddEigenfun, hnot1, ht0.le]
          have hd : HasDerivAt (fun t => Real.sin (k * a) * Real.exp (-κ * (t - a)))
              (-κ * Real.sin (k * a) * Real.exp (-κ * (x - a))) x := by
            have h1 : HasDerivAt (fun t => -κ * (t - a)) (-κ) x := by
              simpa using ((hasDerivAt_id x).sub_const a).const_mul (-κ)
            convert (h1.exp.const_mul (Real.sin (k * a))) using 1; ring
          have hφ' : φ' x = -κ * Real.sin (k * a) * Real.exp (-κ * (x - a)) := by
            have hnot1 : ¬ |x| ≤ a := not_le.mpr hgt
            simp [φ', hnot1, hxpos.le]
          rw [hφ']
          exact hd.congr_of_eventuallyEq hEq
      · have habs : |x| = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases eq_or_eq_neg_of_abs_eq habs with hxa | hxa
        · rw [hxa]
          have hφ' : φ' a = k * Real.cos (k * a) := by simp [φ', abs_of_pos ha]
          rw [hφ']
          refine hasDerivAt_of_left_right ?_ ?_
          · have hEq : φ =ᶠ[𝓝[Iic a] a] fun t => Real.sin (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              simp [φ, oddEigenfun, abs_le.mpr ⟨le_of_lt (mem_Ioi.mp ht1), mem_Iic.mp ht2⟩]
            have hd : HasDerivAt (fun t => Real.sin (k * t)) (k * Real.cos (k * a)) a :=
              hasDerivAt_real_sin_mul k a
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, oddEigenfun, abs_of_pos ha])
          · have hEq : φ =ᶠ[𝓝[Ici a] a] fun t => Real.sin (k * a) * Real.exp (-κ * (t - a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
              by_cases hta : t = a
              · subst hta; simp [φ, oddEigenfun, abs_of_pos ha]
              · have hnot : ¬ |t| ≤ a := by
                  rw [abs_of_pos ht0]
                  exact not_le.mpr (lt_of_le_of_ne (mem_Ici.mp ht) (Ne.symm hta))
                simp [φ, oddEigenfun, hnot, ht0.le]
            have hd : HasDerivAt (fun t => Real.sin (k * a) * Real.exp (-κ * (t - a)))
                (k * Real.cos (k * a)) a := by
              have h1 : HasDerivAt (fun t => -κ * (t - a)) (-κ) a := by
                simpa using ((hasDerivAt_id a).sub_const a).const_mul (-κ)
              convert (h1.exp.const_mul (Real.sin (k * a))) using 1
              simp only [sub_self, mul_zero, Real.exp_zero]
              linarith
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, oddEigenfun, abs_of_pos ha])
        · rw [hxa]
          have hφ' : φ' (-a) = k * Real.cos (k * a) := by
            simp [φ', abs_neg, abs_of_pos ha, Real.cos_neg]
          rw [hφ']
          refine hasDerivAt_of_left_right ?_ ?_
          · have hEq : φ =ᶠ[𝓝[Iic (-a)] (-a)] fun t =>
                -Real.sin (k * a) * Real.exp (κ * (t + a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : t < 0 := by linarith [mem_Iic.mp ht]
              by_cases hta : t = -a
              · subst hta; simp [φ, oddEigenfun, abs_neg, abs_of_pos ha, Real.sin_neg]
              · have hnot1 : ¬ |t| ≤ a := by
                  rw [abs_of_neg ht0]; linarith [lt_of_le_of_ne (mem_Iic.mp ht) hta]
                have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
                simp [φ, oddEigenfun, hnot1, hnot2]
            have hd : HasDerivAt (fun t => -Real.sin (k * a) * Real.exp (κ * (t + a)))
                (k * Real.cos (k * a)) (-a) := by
              have h1 : HasDerivAt (fun t => κ * (t + a)) κ (-a) := by
                simpa using ((hasDerivAt_id (-a)).add_const a).const_mul κ
              convert (h1.exp.const_mul (-Real.sin (k * a))) using 1
              simp only [neg_add_cancel, mul_zero, Real.exp_zero]
              linarith
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, oddEigenfun, abs_neg, abs_of_pos ha, Real.sin_neg])
          · have hEq : φ =ᶠ[𝓝[Ici (-a)] (-a)] fun t => Real.sin (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              simp [φ, oddEigenfun, abs_le.mpr ⟨mem_Ici.mp ht2, le_of_lt (mem_Iio.mp ht1)⟩]
            have hd : HasDerivAt (fun t => Real.sin (k * t)) (k * Real.cos (k * a)) (-a) := by
              convert hasDerivAt_real_sin_mul k (-a) using 1
              rw [mul_neg, Real.cos_neg]
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by simp [φ, oddEigenfun, abs_neg, abs_of_pos ha])
  have hcont_φ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hderiv_φ x).continuousAt
  have hcont_φ' : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : |x| < a
    · have hEq : φ' =ᶠ[𝓝 x] fun t => k * Real.cos (k * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
        simp [φ', (abs_lt.mpr ht).le]
      exact (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousAt.congr hEq.symm
    · by_cases hgt : a < |x|
      · have hxne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
        rcases lt_or_gt_of_ne hxne with hxneg | hxpos
        · have hxa : x < -a := by rw [abs_of_neg hxneg] at hgt; linarith
          have hEq : φ' =ᶠ[𝓝 x] fun t => -κ * Real.sin (k * a) * Real.exp (κ * (t + a)) := by
            filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht
            have ht0 : t < 0 := by linarith [mem_Iio.mp ht]
            have hnot1 : ¬ |t| ≤ a := by rw [abs_of_neg ht0]; linarith [mem_Iio.mp ht]
            have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
            simp [φ', hnot1, hnot2]
          exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_id.add continuous_const)))).continuousAt.congr hEq.symm
        · have hxa : a < x := by rw [abs_of_pos hxpos] at hgt; linarith
          have hEq : φ' =ᶠ[𝓝 x] fun t => -κ * Real.sin (k * a) * Real.exp (-κ * (t - a)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hxa] with t ht
            have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
            have hnot1 : ¬ |t| ≤ a := by rw [abs_of_pos ht0]; linarith [mem_Ioi.mp ht]
            simp [φ', hnot1, ht0.le]
          exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_id.sub continuous_const)))).continuousAt.congr hEq.symm
      · have habs : |x| = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases eq_or_eq_neg_of_abs_eq habs with hxa | hxa
        · rw [hxa, continuousAt_iff_continuous_left_right]
          constructor
          · have hEq : φ' =ᶠ[𝓝[Iic a] a] fun t => k * Real.cos (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              simp [φ', abs_le.mpr ⟨le_of_lt (mem_Ioi.mp ht1), mem_Iic.mp ht2⟩]
            have hc : ContinuousWithinAt (fun t => k * Real.cos (k * t)) (Iic a) a :=
              (continuous_const.mul (Real.continuous_cos.comp
                (continuous_const.mul continuous_id))).continuousWithinAt
            exact hc.congr_of_eventuallyEq hEq (by simp [φ', abs_of_pos ha])
          · have hEq : φ' =ᶠ[𝓝[Ici a] a]
                fun t => -κ * Real.sin (k * a) * Real.exp (-κ * (t - a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
              by_cases hta : t = a
              · subst hta; simp only [φ', abs_of_pos ha, le_refl, ↓reduceIte, sub_self, mul_zero,
                  Real.exp_zero, mul_one]; linarith
              · have hnot : ¬ |t| ≤ a := by
                  rw [abs_of_pos ht0]
                  exact not_le.mpr (lt_of_le_of_ne (mem_Ici.mp ht) (Ne.symm hta))
                simp [φ', hnot, ht0.le]
            have hc : ContinuousWithinAt (fun t => -κ * Real.sin (k * a) * Real.exp (-κ * (t - a)))
                (Ici a) a :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.sub continuous_const)))).continuousWithinAt
            refine hc.congr_of_eventuallyEq hEq ?_
            simp only [φ', abs_of_pos ha, le_refl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero,
              mul_one]
            linarith
        · rw [hxa, continuousAt_iff_continuous_left_right]
          constructor
          · have hEq : φ' =ᶠ[𝓝[Iic (-a)] (-a)] fun t =>
                -κ * Real.sin (k * a) * Real.exp (κ * (t + a)) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht0 : t < 0 := by linarith [mem_Iic.mp ht]
              by_cases hta : t = -a
              · subst hta; simp only [φ', abs_neg, abs_of_pos ha, le_refl, ↓reduceIte, mul_neg,
                  Real.cos_neg, neg_add_cancel, mul_zero, Real.exp_zero, mul_one]; linarith
              · have hnot1 : ¬ |t| ≤ a := by
                  rw [abs_of_neg ht0]; linarith [lt_of_le_of_ne (mem_Iic.mp ht) hta]
                have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
                simp [φ', hnot1, hnot2]
            have hc : ContinuousWithinAt (fun t => -κ * Real.sin (k * a) * Real.exp (κ * (t + a)))
                (Iic (-a)) (-a) :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.add continuous_const)))).continuousWithinAt
            refine hc.congr_of_eventuallyEq hEq ?_
            simp only [φ', abs_neg, abs_of_pos ha, le_refl, ↓reduceIte, mul_neg, Real.cos_neg,
              neg_add_cancel, mul_zero, Real.exp_zero, mul_one]
            linarith
          · have hEq : φ' =ᶠ[𝓝[Ici (-a)] (-a)] fun t => k * Real.cos (k * t) := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show -a < a by linarith)),
                self_mem_nhdsWithin] with t ht1 ht2
              simp [φ', abs_le.mpr ⟨mem_Ici.mp ht2, le_of_lt (mem_Iio.mp ht1)⟩]
            have hc : ContinuousWithinAt (fun t => k * Real.cos (k * t)) (Ici (-a)) (-a) :=
              (continuous_const.mul (Real.continuous_cos.comp
                (continuous_const.mul continuous_id))).continuousWithinAt
            exact hc.congr_of_eventuallyEq hEq (by simp [φ', abs_neg, abs_of_pos ha])
  have hmem : MemLp (fun x : ℝ => (φ x : ℂ)) 2 volume := by
    refine memLp_of_exp_decay hκ_pos hcont_φ (C := Real.exp (κ * a)) (fun x => ?_)
    by_cases h : |x| ≤ a
    · simp only [φ, oddEigenfun, h, ↓reduceIte]
      have h1 : |Real.sin (k * x)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : 1 ≤ Real.exp (κ * a) * Real.exp (-κ * |x|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      linarith
    · simp only [φ, oddEigenfun, h, ↓reduceIte]
      split_ifs with hx
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |Real.sin (k * a)| ≤ 1 := Real.abs_sin_le_one _
        have h2 : Real.exp (-κ * (x - a)) = Real.exp (κ * a) * Real.exp (-κ * |x|) := by
          rw [abs_of_nonneg hx, ← Real.exp_add]; congr 1; ring
        rw [h2]
        have hexp_pos : 0 < Real.exp (κ * a) * Real.exp (-κ * |x|) := by positivity
        calc
          |Real.sin (k * a)| * (Real.exp (κ * a) * Real.exp (-κ * |x|))
              ≤ 1 * (Real.exp (κ * a) * Real.exp (-κ * |x|)) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
          _ = Real.exp (κ * a) * Real.exp (-κ * |x|) := one_mul _
      · rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have h1 : |Real.sin (k * a)| ≤ 1 := Real.abs_sin_le_one _
        have h2 : Real.exp (κ * (x + a)) = Real.exp (κ * a) * Real.exp (-κ * |x|) := by
          rw [abs_of_neg (not_le.mp hx), ← Real.exp_add]; congr 1; ring
        rw [h2]
        have hexp_pos : 0 < Real.exp (κ * a) * Real.exp (-κ * |x|) := by positivity
        calc
          |Real.sin (k * a)| * (Real.exp (κ * a) * Real.exp (-κ * |x|))
              ≤ 1 * (Real.exp (κ * a) * Real.exp (-κ * |x|)) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
          _ = Real.exp (κ * a) * Real.exp (-κ * |x|) := one_mul _
  have hC1 : ContDiff ℝ 1 (fun x : ℝ => (φ x : ℂ)) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_ofReal_comp (hderiv_φ x)).differentiableAt,
      by
        have hEq : deriv (fun t : ℝ => (φ t : ℂ)) = fun t => (φ' t : ℂ) :=
          funext fun t => (hasDerivAt_ofReal_comp (hderiv_φ t)).deriv
        rw [hEq]
        exact Complex.continuous_ofReal.comp hcont_φ'⟩
  have hne : (fun x : ℝ => (φ x : ℂ)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 a
    have h2 : deriv (fun t : ℝ => (φ t : ℂ)) 0 = 0 := by rw [h0]; simp
    have h3 : deriv (fun t : ℝ => (φ t : ℂ)) 0 = (k : ℂ) := by
      have hd := (hasDerivAt_ofReal_comp (hderiv_φ 0)).deriv
      rw [hd]
      simp [φ', ha.le]
    rw [h3] at h2
    exact Complex.ofReal_ne_zero.mpr hk_pos.ne' h2
  refine ⟨hne, hmem, hC1, fun x hx1 hx2 => ?_⟩
  have hderiv_eq : deriv (fun t : ℝ => (φ t : ℂ)) = fun t => (φ' t : ℂ) :=
    funext fun t => (hasDerivAt_ofReal_comp (hderiv_φ t)).deriv
  rw [hderiv_eq]
  have hk2 : k ^ 2 = 2 * m * (E + V₀) / ħ ^ 2 := by
    simp only [k]; rw [div_pow, Real.sq_sqrt (by nlinarith [hE.1])]
  have hκ2 : κ ^ 2 = -2 * m * E / ħ ^ 2 := by
    simp only [κ]; rw [div_pow, Real.sq_sqrt (by nlinarith [hE.2])]
  by_cases hlt : |x| < a
  · have hEq : (fun t : ℝ => (φ' t : ℂ)) =ᶠ[𝓝 x] fun t => ((k * Real.cos (k * t) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
      simp [φ', (abs_lt.mpr ht).le]
    have hd2 : HasDerivAt (fun t : ℝ => ((k * Real.cos (k * t) : ℝ) : ℂ))
        ((-(k ^ 2) * Real.sin (k * x) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun t => k * Real.cos (k * t)) (-(k ^ 2) * Real.sin (k * x)) x := by
        convert ((hasDerivAt_real_cos_mul k x).const_mul k) using 1; ring
      exact hasDerivAt_ofReal_comp h1
    have hd2' := hd2.congr_of_eventuallyEq hEq
    refine ⟨hd2'.differentiableAt, ?_⟩
    rw [hd2'.deriv]
    simp only [finiteSquareWellPotential, hlt, ↓reduceIte, oddEigenfun, hlt.le]
    rw [hk2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']
    ring
  · have hgt : a < |x| := lt_of_le_of_ne (not_lt.mp hlt) (by
      intro heq
      rcases eq_or_eq_neg_of_abs_eq heq.symm with hxa | hxa
      · exact hx2 hxa
      · exact hx1 hxa)
    have hxne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
    rcases lt_or_gt_of_ne hxne with hxneg | hxpos
    · have hxa : x < -a := by rw [abs_of_neg hxneg] at hgt; linarith
      have hEq : (fun t : ℝ => (φ' t : ℂ)) =ᶠ[𝓝 x]
          fun t => ((-κ * Real.sin (k * a) * Real.exp (κ * (t + a)) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht
        have ht0 : t < 0 := by linarith [mem_Iio.mp ht]
        have hnot1 : ¬ |t| ≤ a := by rw [abs_of_neg ht0]; linarith [mem_Iio.mp ht]
        have hnot2 : ¬ 0 ≤ t := not_le.mpr ht0
        simp [φ', hnot1, hnot2]
      have hd2 : HasDerivAt
          (fun t : ℝ => ((-κ * Real.sin (k * a) * Real.exp (κ * (t + a)) : ℝ) : ℂ))
          ((-(κ ^ 2) * Real.sin (k * a) * Real.exp (κ * (x + a)) : ℝ) : ℂ) x := by
        have h1 : HasDerivAt (fun t => -κ * Real.sin (k * a) * Real.exp (κ * (t + a)))
            (-(κ ^ 2) * Real.sin (k * a) * Real.exp (κ * (x + a))) x := by
          have ha1 : HasDerivAt (fun t => κ * (t + a)) κ x := by
            simpa using ((hasDerivAt_id x).add_const a).const_mul κ
          convert (ha1.exp.const_mul (-κ * Real.sin (k * a))) using 1; ring
        exact hasDerivAt_ofReal_comp h1
      have hd2' := hd2.congr_of_eventuallyEq hEq
      refine ⟨hd2'.differentiableAt, ?_⟩
      rw [hd2'.deriv]
      have hnot1 : ¬ |x| ≤ a := not_le.mpr hgt
      have hnot2 : ¬ 0 ≤ x := not_le.mpr hxneg
      simp only [finiteSquareWellPotential, hlt, ↓reduceIte, oddEigenfun, hnot1, hnot2]
      rw [hκ2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']
      ring
    · have hxa : a < x := by rw [abs_of_pos hxpos] at hgt; linarith
      have hEq : (fun t : ℝ => (φ' t : ℂ)) =ᶠ[𝓝 x]
          fun t => ((-κ * Real.sin (k * a) * Real.exp (-κ * (t - a)) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxa] with t ht
        have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
        have hnot1 : ¬ |t| ≤ a := by rw [abs_of_pos ht0]; linarith [mem_Ioi.mp ht]
        simp [φ', hnot1, ht0.le]
      have hd2 : HasDerivAt
          (fun t : ℝ => ((-κ * Real.sin (k * a) * Real.exp (-κ * (t - a)) : ℝ) : ℂ))
          ((κ ^ 2 * Real.sin (k * a) * Real.exp (-κ * (x - a)) : ℝ) : ℂ) x := by
        have h1 : HasDerivAt (fun t => -κ * Real.sin (k * a) * Real.exp (-κ * (t - a)))
            (κ ^ 2 * Real.sin (k * a) * Real.exp (-κ * (x - a))) x := by
          have ha1 : HasDerivAt (fun t => -κ * (t - a)) (-κ) x := by
            simpa using ((hasDerivAt_id x).sub_const a).const_mul (-κ)
          convert (ha1.exp.const_mul (-κ * Real.sin (k * a))) using 1; ring
        exact hasDerivAt_ofReal_comp h1
      have hd2' := hd2.congr_of_eventuallyEq hEq
      refine ⟨hd2'.differentiableAt, ?_⟩
      rw [hd2'.deriv]
      have hnot1 : ¬ |x| ≤ a := not_le.mpr hgt
      simp only [finiteSquareWellPotential, hlt, ↓reduceIte, oddEigenfun, hnot1, hxpos.le]
      rw [hκ2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']
      ring

/-! ### Structure of solutions for `E ∈ (-V₀, 0)` -/

private lemma solution_char_in_well {m ħ a V₀ E : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hE : E ∈ Ioo (-V₀) 0)
    {ψ : ℝ → ℂ} (hsol : IsFiniteSquareWellSolution m ħ a V₀ E ψ) :
    let k : ℝ := Real.sqrt (2 * m * (E + V₀)) / ħ
    let κ : ℝ := Real.sqrt (-2 * m * E) / ħ
    ∃ C D : ℂ,
      (∀ x : ℝ, ψ x = C * (evenEigenfun a k κ x : ℂ) + D * (oddEigenfun a k κ x : ℂ)) ∧
      C * (((k * Real.sin (k * a) - κ * Real.cos (k * a) : ℝ) : ℂ)) = 0 ∧
      D * (((k * Real.cos (k * a) + κ * Real.sin (k * a) : ℝ) : ℂ)) = 0 := by
  intro k κ
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.1])) hħ
  have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.2])) hħ
  have hk2 : k ^ 2 = (2 * m / ħ ^ 2) * (E + V₀) := by
    simp only [k]; rw [div_pow, Real.sq_sqrt (by nlinarith [hE.1])]; field_simp [hħ.ne']
  obtain ⟨hR, hL, hda, hdma⟩ := solution_exterior_neg hm hħ ha hE.2 hsol
  have hode_in : ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x = -((k ^ 2 : ℝ) : ℂ) * ψ x := by
    intro x hx
    have h := schrodinger_eq_mul hm hħ hsol (mem_Ioo.mp hx).1.ne' (mem_Ioo.mp hx).2.ne
    have hpot : finiteSquareWellPotential a V₀ x = -V₀ := by
      simp only [finiteSquareWellPotential]
      rw [ite_eq_left (abs_lt.mpr (mem_Ioo.mp hx))]
    rw [hpot] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, hk2]; push_cast; ring
  obtain ⟨C, D, hCD⟩ := ode_harm_general isOpen_Ioo (convex_Ioo (-a) a) hk_pos hsol.2.1 hode_in
    (show (0 : ℝ) ∈ Ioo (-a) a by constructor <;> linarith)
  have hcontψ : Continuous ψ := hsol.2.1.continuous
  have hcontd : Continuous (deriv ψ) := hsol.2.1.continuous_deriv le_rfl
  have hcl1 : EqOn ψ (fun x => C * (Real.cos (k * x) : ℂ) + D * (Real.sin (k * x) : ℂ))
      (Icc (-a) a) :=
    EqOn.of_subset_closure (fun x hx => (hCD x hx).1) hcontψ.continuousOn
      ((continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
  have hcl2 : EqOn (deriv ψ) (fun x => -C * (k : ℂ) * (Real.sin (k * x) : ℂ) +
      D * (k : ℂ) * (Real.cos (k * x) : ℂ)) (Icc (-a) a) :=
    EqOn.of_subset_closure (fun x hx => (hCD x hx).2) hcontd.continuousOn
      ((continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
  have hψa := hcl1 (right_mem_Icc.mpr (by linarith))
  have hda' := hcl2 (right_mem_Icc.mpr (by linarith))
  have hψma := hcl1 (left_mem_Icc.mpr (by linarith))
  have hdma' := hcl2 (left_mem_Icc.mpr (by linarith))
  dsimp only at hψa hda' hψma hdma'
  rw [mul_neg, Real.cos_neg, Real.sin_neg] at hψma hdma'
  have hbcR : -C * (k : ℂ) * (Real.sin (k * a) : ℂ) + D * (k : ℂ) * (Real.cos (k * a) : ℂ) =
      -(κ : ℂ) * (C * (Real.cos (k * a) : ℂ) + D * (Real.sin (k * a) : ℂ)) := by
    rw [← hda', ← hψa, hda]
  have hbcL : C * (k : ℂ) * (Real.sin (k * a) : ℂ) + D * (k : ℂ) * (Real.cos (k * a) : ℂ) =
      (κ : ℂ) * (C * (Real.cos (k * a) : ℂ) - D * (Real.sin (k * a) : ℂ)) := by
    have h1 : deriv ψ (-a) = C * (k : ℂ) * (Real.sin (k * a) : ℂ) +
        D * (k : ℂ) * (Real.cos (k * a) : ℂ) := by
      rw [hdma']; push_cast; ring
    have h2 : ψ (-a) = C * (Real.cos (k * a) : ℂ) - D * (Real.sin (k * a) : ℂ) := by
      rw [hψma]; push_cast; ring
    rw [← h1, ← h2, hdma]
  refine ⟨C, D, fun x => ?_, ?_, ?_⟩
  · by_cases hx : |x| ≤ a
    · simp only [evenEigenfun, oddEigenfun, hx, ↓reduceIte]
      exact hcl1 (abs_le.mp hx)
    · have hgt : a < |x| := not_le.mp hx
      by_cases hx0 : 0 ≤ x
      · have hxa : a ≤ x := by rw [abs_of_nonneg hx0] at hgt; exact hgt.le
        simp only [evenEigenfun, oddEigenfun, hx, ↓reduceIte, hx0]
        rw [abs_of_nonneg hx0, hR x hxa, hψa]
        simp only [Complex.ofReal_mul]
        ring
      · have hxa : x ≤ -a := by rw [abs_of_neg (not_le.mp hx0)] at hgt; linarith
        simp only [evenEigenfun, oddEigenfun, hx, ↓reduceIte, hx0]
        rw [abs_of_neg (not_le.mp hx0), hL x hxa, hψma]
        have hexp : -κ * (-x - a) = κ * (x + a) := by ring
        rw [hexp]
        simp only [Complex.ofReal_mul, Complex.ofReal_neg]
        ring
  · have h2C : (2 : ℂ) * (C * (((k * Real.sin (k * a) - κ * Real.cos (k * a) : ℝ) : ℂ))) = 0 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination hbcL - hbcR
    exact (mul_eq_zero.mp h2C).resolve_left (by norm_num)
  · have h2D : (2 : ℂ) * (D * (((k * Real.cos (k * a) + κ * Real.sin (k * a) : ℝ) : ℂ))) = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination hbcR + hbcL
    exact (mul_eq_zero.mp h2D).resolve_left (by norm_num)

private lemma even_odd_not_both {k κ a : ℝ} (hk : 0 < k) (_hκ : 0 < κ) :
    ¬ (k * Real.sin (k * a) - κ * Real.cos (k * a) = 0 ∧
      k * Real.cos (k * a) + κ * Real.sin (k * a) = 0) := by
  rintro ⟨h1, h2⟩
  have hsq : (k * Real.sin (k * a) - κ * Real.cos (k * a)) ^ 2 +
      (k * Real.cos (k * a) + κ * Real.sin (k * a)) ^ 2 = k ^ 2 + κ ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq (k * a)
    nlinarith [sq_nonneg k, sq_nonneg κ]
  rw [h1, h2] at hsq
  nlinarith [sq_pos_of_pos hk, sq_nonneg κ]

private lemma phase_relations {m ħ a V₀ E : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hE : E ∈ Ioo (-V₀) 0) :
    let z₀ := finiteSquareWellDepthPhase m ħ a V₀
    let z := finiteSquareWellPhase m ħ a V₀ E
    let k := Real.sqrt (2 * m * (E + V₀)) / ħ
    let κ := Real.sqrt (-2 * m * E) / ħ
    z ∈ Ioo 0 z₀ ∧
    k * a = z ∧
    κ * a = Real.sqrt (z₀ ^ 2 - z ^ 2) ∧
    E + V₀ = ħ ^ 2 * z ^ 2 / (2 * m * a ^ 2) := by
  intro z₀ z k κ
  have hz_pos : 0 < z := div_pos (mul_pos ha (Real.sqrt_pos.mpr (by nlinarith [hE.1]))) hħ
  have hz_lt : z < z₀ := by
    simp only [z, z₀, finiteSquareWellPhase, finiteSquareWellDepthPhase]
    have h1 : 2 * m * (E + V₀) < 2 * m * V₀ := by nlinarith [hE.2]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by nlinarith [hE.1]) h1) ha) hħ
  have hka : k * a = z := by simp only [k, z, finiteSquareWellPhase]; ring
  have hκa_nonneg : 0 ≤ κ * a := by
    simp only [κ]; positivity
  have hκa_sq : (κ * a) ^ 2 = z₀ ^ 2 - z ^ 2 := by
    simp only [κ, z₀, z, finiteSquareWellDepthPhase, finiteSquareWellPhase]
    rw [mul_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by nlinarith [hE.2]), Real.sq_sqrt (by nlinarith [hE.1, hE.2]),
      Real.sq_sqrt (by nlinarith [hE.1])]
    field_simp [hħ.ne']
    ring
  have hκa : κ * a = Real.sqrt (z₀ ^ 2 - z ^ 2) := by
    rw [← hκa_sq, Real.sqrt_sq hκa_nonneg]
  have hEV : E + V₀ = ħ ^ 2 * z ^ 2 / (2 * m * a ^ 2) := by
    simp only [z, finiteSquareWellPhase]
    rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith [hE.1])]
    field_simp [hm.ne', hħ.ne', ha.ne']
  exact ⟨⟨hz_pos, hz_lt⟩, hka, hκa, hEV⟩

private lemma even_match_iff_tan {z z₀ : ℝ} (hz : 0 < z) (hlt : z < z₀) :
    (z * Real.sin z = Real.sqrt (z₀ ^ 2 - z ^ 2) * Real.cos z) ↔
      (Real.cos z ≠ 0 ∧ z * Real.tan z = Real.sqrt (z₀ ^ 2 - z ^ 2)) := by
  have hrad : 0 < Real.sqrt (z₀ ^ 2 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  constructor
  · intro h
    have hcos : Real.cos z ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at h
      have hs : Real.sin z = 0 := (mul_eq_zero.mp h).resolve_left hz.ne'
      have := Real.sin_sq_add_cos_sq z
      rw [hs, hc] at this; norm_num at this
    refine ⟨hcos, ?_⟩
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    linarith
  · rintro ⟨hcos, htan⟩
    rw [Real.tan_eq_sin_div_cos] at htan
    field_simp [hcos] at htan
    linarith

private lemma odd_match_iff_cot {z z₀ : ℝ} (hz : 0 < z) (hlt : z < z₀) :
    (z * Real.cos z = -Real.sqrt (z₀ ^ 2 - z ^ 2) * Real.sin z) ↔
      (Real.sin z ≠ 0 ∧ -z * Real.cot z = Real.sqrt (z₀ ^ 2 - z ^ 2)) := by
  have hrad : 0 < Real.sqrt (z₀ ^ 2 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  constructor
  · intro h
    have hsin : Real.sin z ≠ 0 := by
      intro hs
      rw [hs, mul_zero] at h
      have hc : Real.cos z = 0 := (mul_eq_zero.mp h).resolve_left hz.ne'
      have := Real.sin_sq_add_cos_sq z
      rw [hs, hc] at this; norm_num at this
    refine ⟨hsin, ?_⟩
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hsin]
    linarith
  · rintro ⟨hsin, hcot⟩
    rw [Real.cot_eq_cos_div_sin] at hcot
    field_simp [hsin] at hcot
    linarith

private lemma solution_smul_closed {m ħ a V₀ E : ℝ} {ψ : ℝ → ℂ} (c : ℂ)
    (hsol : IsFiniteSquareWellSolution m ħ a V₀ E ψ) :
    IsFiniteSquareWellSolution m ħ a V₀ E (c • ψ) := by
  refine ⟨hsol.1.const_smul c, contDiff_const.smul hsol.2.1, fun x hx1 hx2 => ?_⟩
  have h1 : deriv (c • ψ) = c • deriv ψ := by
    funext t
    exact ((hsol.2.1.differentiable one_ne_zero t).hasDerivAt.const_mul c).deriv
  obtain ⟨hd, heq⟩ := hsol.2.2 x hx1 hx2
  rw [h1]
  have hd2 : HasDerivAt (c • deriv ψ) (c * deriv (deriv ψ) x) x :=
    hd.hasDerivAt.const_mul c
  refine ⟨hd2.differentiableAt, ?_⟩
  rw [hd2.deriv]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * heq

/-! ### Transcendental root existence, uniqueness, counting, and limit -/

private lemma cos_sin_signs_even_interval (n : ℕ) {z : ℝ}
    (hz : z ∈ Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2)) :
    (Even n → 0 < Real.cos z ∧ 0 < Real.sin z) ∧
    (Odd n → Real.cos z < 0 ∧ Real.sin z < 0) ∧
    Real.cos z ≠ 0 ∧ 0 < Real.tan z := by
  let t : ℝ := z - (n : ℝ) * Real.pi
  have ht : t ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz_eq : z = t + (n : ℝ) * Real.pi := by simp [t]
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hsin_t : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hcos_z : Real.cos z = (-1 : ℝ) ^ n * Real.cos t := by
    rw [hz_eq, Real.cos_add_nat_mul_pi]
  have hsin_z : Real.sin z = (-1 : ℝ) ^ n * Real.sin t := by
    rw [hz_eq, Real.sin_add_nat_mul_pi]
  have htan_z : Real.tan z = Real.tan t := by
    rw [Real.tan_eq_sin_div_cos, hsin_z, hcos_z,
      mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)),
      ← Real.tan_eq_sin_div_cos]
  refine ⟨fun he => ?_, fun ho => ?_, ?_, ?_⟩
  · rw [hcos_z, hsin_z, he.neg_one_pow, one_mul, one_mul]; exact ⟨hcos_t, hsin_t⟩
  · rw [hcos_z, hsin_z, ho.neg_one_pow]; exact ⟨by linarith, by linarith⟩
  · rw [hcos_z]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hcos_t.ne'
  · rw [htan_z, Real.tan_eq_sin_div_cos]; exact div_pos hsin_t hcos_t

private lemma cos_sin_signs_odd_interval (n : ℕ) {z : ℝ}
    (hz : z ∈ Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) :
    Real.sin z ≠ 0 ∧ Real.cot z < 0 ∧ Real.tan z < 0 := by
  let t : ℝ := z - (n : ℝ) * Real.pi
  have ht : t ∈ Ioo (Real.pi / 2) Real.pi := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz_eq : z = t + (n : ℝ) * Real.pi := by simp [t]
  have hcos_t : Real.cos t < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2, Real.pi_pos])
  have hsin_t : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  have hcos_z : Real.cos z = (-1 : ℝ) ^ n * Real.cos t := by
    rw [hz_eq, Real.cos_add_nat_mul_pi]
  have hsin_z : Real.sin z = (-1 : ℝ) ^ n * Real.sin t := by
    rw [hz_eq, Real.sin_add_nat_mul_pi]
  have hcot_z : Real.cot z = Real.cos t / Real.sin t := by
    rw [Real.cot_eq_cos_div_sin, hcos_z, hsin_z,
      mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))]
  have htan_z : Real.tan z = Real.sin t / Real.cos t := by
    rw [Real.tan_eq_sin_div_cos, hcos_z, hsin_z,
      mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsin_z]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hsin_t.ne'
  · rw [hcot_z]; exact div_neg_of_neg_of_pos hcos_t hsin_t
  · rw [htan_z]; exact div_neg_of_pos_of_neg hsin_t hcos_t

private lemma strictMonoOn_z_tan (n : ℕ) :
    StrictMonoOn (fun z : ℝ => z * Real.tan z)
      (Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2)) := by
  have hderiv : ∀ z ∈ Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2),
      HasDerivAt (fun t : ℝ => t * Real.tan t) (Real.tan z + z / Real.cos z ^ 2) z := by
    intro z hz
    have hcos := (cos_sin_signs_even_interval n hz).2.2.1
    have h1 := (hasDerivAt_id z).mul (Real.hasDerivAt_tan hcos)
    convert h1 using 1
    · funext t; simp
    · simp only [id_eq]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun z hz => (hderiv z hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    rw [(hderiv z hz).deriv]
    have htan := (cos_sin_signs_even_interval n hz).2.2.2
    have hcos := (cos_sin_signs_even_interval n hz).2.2.1
    have hzpos : 0 < z := lt_of_le_of_lt (by positivity) hz.1
    have h2 : 0 < z / Real.cos z ^ 2 := div_pos hzpos (sq_pos_of_ne_zero hcos)
    linarith

private lemma strictMonoOn_neg_z_cot (n : ℕ) :
    StrictMonoOn (fun z : ℝ => -z * Real.cot z)
      (Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) := by
  have hderiv : ∀ z ∈ Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi),
      HasDerivAt (fun t : ℝ => -t * Real.cot t) (-Real.cot z + z / Real.sin z ^ 2) z := by
    intro z hz
    have hsin := (cos_sin_signs_odd_interval n hz).1
    have hcot : HasDerivAt Real.cot (-(1 / Real.sin z ^ 2)) z := by
      have h1 : HasDerivAt (fun t => Real.cos t / Real.sin t)
          ((-Real.sin z * Real.sin z - Real.cos z * Real.cos z) / Real.sin z ^ 2) z :=
        (Real.hasDerivAt_cos z).div (Real.hasDerivAt_sin z) hsin
      convert h1 using 1
      · funext t; exact Real.cot_eq_cos_div_sin t
      · have htrig := Real.sin_sq_add_cos_sq z
        field_simp [hsin]
        nlinarith
    have h1 := ((hasDerivAt_id z).neg).mul hcot
    convert h1 using 1
    · funext t; simp
    · simp only [Pi.neg_apply, id_eq]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun z hz => (hderiv z hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    rw [(hderiv z hz).deriv]
    have hsin := (cos_sin_signs_odd_interval n hz).1
    have hcot := (cos_sin_signs_odd_interval n hz).2.1
    have hzpos : 0 < z := lt_of_le_of_lt (by positivity) hz.1
    have h2 : 0 < z / Real.sin z ^ 2 := div_pos hzpos (sq_pos_of_ne_zero hsin)
    linarith

private lemma strictMonoOn_neg_sqrt_sub {z₀ : ℝ} (hz₀ : 0 < z₀) :
    StrictMonoOn (fun z : ℝ => -Real.sqrt (z₀ ^ 2 - z ^ 2)) (Icc 0 z₀) := by
  intro x hx y hy hxy
  simp only [neg_lt_neg_iff]
  refine Real.sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) ?_
  nlinarith [hx.1, hy.1]

private lemma existsUnique_even_root {z₀ : ℝ} (n : ℕ) (hstart : (n : ℝ) * Real.pi < z₀) :
    ∃! z : ℝ, z ∈ Ioo ((n : ℝ) * Real.pi) (min ((n : ℝ) * Real.pi + Real.pi / 2) z₀) ∧
      z * Real.tan z = Real.sqrt (z₀ ^ 2 - z ^ 2) := by
  let a := (n : ℝ) * Real.pi
  let b := min (a + Real.pi / 2) z₀
  have hab : a < b := lt_min (by simp only [a]; linarith [Real.pi_pos]) hstart
  have hz₀ : 0 < z₀ := lt_of_le_of_lt (by positivity) hstart
  let f : ℝ → ℝ := fun z => z * Real.tan z - Real.sqrt (z₀ ^ 2 - z ^ 2)
  have hf_mono : StrictMonoOn f (Ioo a b) := by
    intro x hx y hy hxy
    have h1 := strictMonoOn_z_tan n ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
      ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩ hxy
    have h2 := strictMonoOn_neg_sqrt_sub hz₀
      ⟨le_of_lt (lt_of_le_of_lt (by positivity) hx.1),
        le_of_lt (lt_of_lt_of_le hx.2 (min_le_right _ _))⟩
      ⟨le_of_lt (lt_of_le_of_lt (by positivity) hy.1),
        le_of_lt (lt_of_lt_of_le hy.2 (min_le_right _ _))⟩
      hxy
    simp only [f]; linarith
  have hf_cont : ContinuousOn f (Ioo a b) := by
    intro z hz
    have hcos := (cos_sin_signs_even_interval n ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩).2.2.1
    exact ((continuousAt_id.mul (Real.continuousAt_tan.mpr hcos)).sub
      (Real.continuous_sqrt.continuousAt.comp
        ((continuous_const.sub (continuous_pow 2)).continuousAt))).continuousWithinAt
  have hneg : ∃ x ∈ Ioo a b, f x < 0 := by
    have htend : Tendsto f (𝓝[>] a) (𝓝 (-Real.sqrt (z₀ ^ 2 - a ^ 2))) := by
      have hcos_a : Real.cos a ≠ 0 := by
        simp only [a, Real.cos_nat_mul_pi]; exact pow_ne_zero n (by norm_num)
      have htan_a : Real.tan a = 0 := by
        simp only [a, Real.tan_eq_sin_div_cos, Real.sin_nat_mul_pi, zero_div]
      have hcont_a : ContinuousAt f a :=
        (continuousAt_id.mul (Real.continuousAt_tan.mpr hcos_a)).sub
          (Real.continuous_sqrt.continuousAt.comp
            ((continuous_const.sub (continuous_pow 2)).continuousAt))
      have hfa : f a = -Real.sqrt (z₀ ^ 2 - a ^ 2) := by simp [f, htan_a]
      rw [← hfa]
      exact hcont_a.continuousWithinAt
    have hneg0 : -Real.sqrt (z₀ ^ 2 - a ^ 2) < 0 := by
      have hpos : 0 < Real.sqrt (z₀ ^ 2 - a ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [show (0 : ℝ) ≤ a by positivity])
      linarith
    have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b ∧ f x < 0 :=
      Filter.inter_mem (Ioo_mem_nhdsGT hab) (htend.eventually (Iio_mem_nhds hneg0))
    exact hev.exists
  have hpos : ∃ y ∈ Ioo a b, 0 < f y := by
    by_cases hle : z₀ < a + Real.pi / 2
    · have hb : b = z₀ := min_eq_right hle.le
      have hcos_b : Real.cos z₀ ≠ 0 :=
        (cos_sin_signs_even_interval n ⟨hstart, hle⟩).2.2.1
      have htan_b : 0 < Real.tan z₀ :=
        (cos_sin_signs_even_interval n ⟨hstart, hle⟩).2.2.2
      have hcont_b : ContinuousAt f z₀ :=
        (continuousAt_id.mul (Real.continuousAt_tan.mpr hcos_b)).sub
          (Real.continuous_sqrt.continuousAt.comp
            ((continuous_const.sub (continuous_pow 2)).continuousAt))
      have hfb : 0 < f z₀ := by
        simp only [f, sub_self, Real.sqrt_zero, sub_zero]
        exact mul_pos hz₀ htan_b
      have hev : ∀ᶠ y in 𝓝[<] z₀, y ∈ Ioo a b ∧ 0 < f y := by
        rw [hb]
        exact Filter.inter_mem (Ioo_mem_nhdsLT hstart)
          (hcont_b.continuousWithinAt.eventually (Ioi_mem_nhds hfb))
      exact hev.exists
    · push Not at hle
      have hb : b = a + Real.pi / 2 := min_eq_left hle
      have htend_cos : Tendsto (fun t : ℝ => Real.cos (t - a)) (𝓝[<] b) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun t : ℝ => Real.cos (t - a)) b :=
            (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
          have hval : Real.cos (b - a) = 0 := by rw [hb]; simp [Real.cos_pi_div_two]
          rw [← hval]
          exact hc.continuousWithinAt
        · filter_upwards [Ioo_mem_nhdsLT hab] with t ht
          have ht' : t - a ∈ Ioo 0 (Real.pi / 2) :=
            ⟨by linarith [ht.1], by rw [hb] at ht; linarith [ht.2]⟩
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, Real.pi_pos], ht'.2⟩
      have htend_sin : Tendsto (fun t : ℝ => Real.sin (t - a)) (𝓝[<] b) (𝓝 1) := by
        have hs : ContinuousAt (fun t : ℝ => Real.sin (t - a)) b :=
          (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousAt
        have hval : Real.sin (b - a) = 1 := by rw [hb]; simp [Real.sin_pi_div_two]
        rw [← hval]
        exact hs.continuousWithinAt
      have htend_tan : Tendsto Real.tan (𝓝[<] b) atTop := by
        have hEq : ∀ᶠ t in 𝓝[<] b, Real.tan t = Real.sin (t - a) * (Real.cos (t - a))⁻¹ := by
          filter_upwards [Ioo_mem_nhdsLT hab] with t ht
          have hteq : t = (t - a) + (n : ℝ) * Real.pi := by simp [a]
          rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
          conv_lhs => rw [hteq]
          rw [Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi, mul_inv,
            show (-1 : ℝ) ^ n * Real.sin (t - a) * (((-1 : ℝ) ^ n)⁻¹ * (Real.cos (t - a))⁻¹) =
              ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n)⁻¹) * (Real.sin (t - a) * (Real.cos (t - a))⁻¹) by ring,
            mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
        refine (Tendsto.pos_mul_atTop one_pos htend_sin
          (tendsto_inv_nhdsGT_zero.comp htend_cos)).congr' (hEq.mono fun _ h => h.symm)
      have hb_pos : 0 < b := lt_of_le_of_lt (by positivity) hab
      have htend_ztan : Tendsto (fun t : ℝ => t * Real.tan t) (𝓝[<] b) atTop :=
        Tendsto.pos_mul_atTop hb_pos continuousWithinAt_id htend_tan
      have hev : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo a b ∧ 0 < f y := by
        filter_upwards [Ioo_mem_nhdsLT hab,
          htend_ztan.eventually (eventually_gt_atTop z₀)] with y hy hgt
        refine ⟨hy, ?_⟩
        have hsqrt_le : Real.sqrt (z₀ ^ 2 - y ^ 2) ≤ z₀ :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg y])).trans_eq (Real.sqrt_sq hz₀.le)
        simp only [f]; linarith
      exact hev.exists
  obtain ⟨x, hx, hfx⟩ := hneg
  obtain ⟨y, hy, hfy⟩ := hpos
  have hxy : x ≤ y := by
    by_contra hlt
    push Not at hlt
    have := hf_mono hy hx hlt
    linarith
  have hsub : Icc x y ⊆ Ioo a b := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
  obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc hxy (hf_cont.mono hsub) ⟨hfx.le, hfy.le⟩
  refine ⟨z, ⟨hsub hz_mem, sub_eq_zero.mp hfz⟩, ?_⟩
  rintro w ⟨hw_mem, hfw⟩
  have hfw0 : f w = 0 := sub_eq_zero.mpr hfw
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · have := hf_mono hw_mem (hsub hz_mem) hlt; linarith
  · rfl
  · have := hf_mono (hsub hz_mem) hw_mem hgt; linarith

private lemma existsUnique_odd_root {z₀ : ℝ} (n : ℕ)
    (hstart : (n : ℝ) * Real.pi + Real.pi / 2 < z₀) :
    ∃! z : ℝ, z ∈ Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (min (((n : ℝ) + 1) * Real.pi) z₀) ∧
      -z * Real.cot z = Real.sqrt (z₀ ^ 2 - z ^ 2) := by
  let a := (n : ℝ) * Real.pi + Real.pi / 2
  let b := min (((n : ℝ) + 1) * Real.pi) z₀
  have hab : a < b := lt_min (by simp only [a]; linarith [Real.pi_pos]) hstart
  have hz₀ : 0 < z₀ := lt_of_le_of_lt (by positivity) hstart
  let f : ℝ → ℝ := fun z => -z * Real.cot z - Real.sqrt (z₀ ^ 2 - z ^ 2)
  have hf_mono : StrictMonoOn f (Ioo a b) := by
    intro x hx y hy hxy
    have h1 := strictMonoOn_neg_z_cot n ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
      ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩ hxy
    have h2 := strictMonoOn_neg_sqrt_sub hz₀
      ⟨le_of_lt (lt_of_le_of_lt (by positivity) hx.1),
        le_of_lt (lt_of_lt_of_le hx.2 (min_le_right _ _))⟩
      ⟨le_of_lt (lt_of_le_of_lt (by positivity) hy.1),
        le_of_lt (lt_of_lt_of_le hy.2 (min_le_right _ _))⟩
      hxy
    simp only [f]; linarith
  have hf_cont : ContinuousOn f (Ioo a b) := by
    intro z hz
    have hsin := (cos_sin_signs_odd_interval n ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩).1
    have hcot_cont : ContinuousAt Real.cot z := by
      have : Real.cot = fun t => Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
      rw [this]
      exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin
    exact ((continuousAt_id.neg.mul hcot_cont).sub
      (Real.continuous_sqrt.continuousAt.comp
        ((continuous_const.sub (continuous_pow 2)).continuousAt))).continuousWithinAt
  have hneg : ∃ x ∈ Ioo a b, f x < 0 := by
    have hsin_a : Real.sin a ≠ 0 := by
      simp only [a, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      exact pow_ne_zero n (by norm_num)
    have hcot_a : Real.cot a = 0 := by
      simp only [a, Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero,
        zero_div]
    have hcot_cont : ContinuousAt Real.cot a := by
      have : Real.cot = fun t => Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
      rw [this]
      exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin_a
    have hcont_a : ContinuousAt f a :=
      (continuousAt_id.neg.mul hcot_cont).sub
        (Real.continuous_sqrt.continuousAt.comp
          ((continuous_const.sub (continuous_pow 2)).continuousAt))
    have hfa : f a = -Real.sqrt (z₀ ^ 2 - a ^ 2) := by simp [f, hcot_a]
    have hneg0 : f a < 0 := by
      rw [hfa]
      have ha_nn : 0 ≤ a := by simp only [a]; positivity
      have ha_lt : a < z₀ := hstart
      have hpos : 0 < Real.sqrt (z₀ ^ 2 - a ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith)
      linarith
    have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b ∧ f x < 0 :=
      Filter.inter_mem (Ioo_mem_nhdsGT hab)
        (hcont_a.continuousWithinAt.eventually (Iio_mem_nhds hneg0))
    exact hev.exists
  have hpos : ∃ y ∈ Ioo a b, 0 < f y := by
    by_cases hle : z₀ < ((n : ℝ) + 1) * Real.pi
    · have hb : b = z₀ := min_eq_right hle.le
      have hsin_b := (cos_sin_signs_odd_interval n ⟨hstart, hle⟩).1
      have hcot_b := (cos_sin_signs_odd_interval n ⟨hstart, hle⟩).2.1
      have hcot_cont : ContinuousAt Real.cot z₀ := by
        have : Real.cot = fun t => Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
        rw [this]
        exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin_b
      have hcont_b : ContinuousAt f z₀ :=
        (continuousAt_id.neg.mul hcot_cont).sub
          (Real.continuous_sqrt.continuousAt.comp
            ((continuous_const.sub (continuous_pow 2)).continuousAt))
      have hfb : 0 < f z₀ := by
        simp only [f, sub_self, Real.sqrt_zero, sub_zero]
        nlinarith
      have hev : ∀ᶠ y in 𝓝[<] z₀, y ∈ Ioo a b ∧ 0 < f y := by
        rw [hb]
        exact Filter.inter_mem (Ioo_mem_nhdsLT hstart)
          (hcont_b.continuousWithinAt.eventually (Ioi_mem_nhds hfb))
      exact hev.exists
    · push Not at hle
      have hb : b = ((n : ℝ) + 1) * Real.pi := min_eq_left hle
      have htend_sin :
          Tendsto (fun t : ℝ => Real.sin (t - (n : ℝ) * Real.pi)) (𝓝[<] b) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hs : ContinuousAt (fun t : ℝ => Real.sin (t - (n : ℝ) * Real.pi)) b :=
            (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousAt
          have hval : Real.sin (b - (n : ℝ) * Real.pi) = 0 := by
            rw [hb]; ring_nf; exact Real.sin_pi
          rw [← hval]
          exact hs.continuousWithinAt
        · filter_upwards [Ioo_mem_nhdsLT hab] with t ht
          have ht1 : Real.pi / 2 < t - (n : ℝ) * Real.pi := by simp only [a] at ht; linarith [ht.1]
          have ht2 : t - (n : ℝ) * Real.pi < Real.pi := by rw [hb] at ht; linarith [ht.2]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) ht2
      have htend_ncos :
          Tendsto (fun t : ℝ => -Real.cos (t - (n : ℝ) * Real.pi)) (𝓝[<] b) (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ => -Real.cos (t - (n : ℝ) * Real.pi)) b :=
          (Real.continuous_cos.comp (continuous_id.sub continuous_const)).neg.continuousAt
        have hval : -Real.cos (b - (n : ℝ) * Real.pi) = 1 := by
          rw [hb]; ring_nf; simp [Real.cos_pi]
        rw [← hval]
        exact hc.continuousWithinAt
      have htend_ncot : Tendsto (fun t : ℝ => -Real.cot t) (𝓝[<] b) atTop := by
        have hEq : ∀ᶠ t in 𝓝[<] b,
            -Real.cot t = (-Real.cos (t - (n : ℝ) * Real.pi)) *
              (Real.sin (t - (n : ℝ) * Real.pi))⁻¹ := by
          filter_upwards [Ioo_mem_nhdsLT hab] with t ht
          have hteq : t = (t - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi := by ring
          rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
          conv_lhs => rw [hteq]
          rw [Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, mul_inv,
            show -((-1 : ℝ) ^ n * Real.cos (t - (n : ℝ) * Real.pi) *
                (((-1 : ℝ) ^ n)⁻¹ * (Real.sin (t - (n : ℝ) * Real.pi))⁻¹)) =
              ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n)⁻¹) *
                (-Real.cos (t - (n : ℝ) * Real.pi) * (Real.sin (t - (n : ℝ) * Real.pi))⁻¹) by ring,
            mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
        refine (Tendsto.pos_mul_atTop one_pos htend_ncos
          (tendsto_inv_nhdsGT_zero.comp htend_sin)).congr' (hEq.mono fun _ h => h.symm)
      have hb_pos : 0 < b := lt_of_le_of_lt (by positivity) hab
      have htend_zncot : Tendsto (fun t : ℝ => -t * Real.cot t) (𝓝[<] b) atTop := by
        have hEq : (fun t : ℝ => -t * Real.cot t) = fun t => t * (-Real.cot t) := by
          funext t; ring
        rw [hEq]
        exact Tendsto.pos_mul_atTop hb_pos continuousWithinAt_id htend_ncot
      have hev : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo a b ∧ 0 < f y := by
        filter_upwards [Ioo_mem_nhdsLT hab,
          htend_zncot.eventually (eventually_gt_atTop z₀)] with y hy hgt
        refine ⟨hy, ?_⟩
        have hsqrt_le : Real.sqrt (z₀ ^ 2 - y ^ 2) ≤ z₀ :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg y])).trans_eq (Real.sqrt_sq hz₀.le)
        simp only [f]; linarith
      exact hev.exists
  obtain ⟨x, hx, hfx⟩ := hneg
  obtain ⟨y, hy, hfy⟩ := hpos
  have hxy : x ≤ y := by
    by_contra hlt
    push Not at hlt
    have := hf_mono hy hx hlt
    linarith
  have hsub : Icc x y ⊆ Ioo a b := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
  obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc hxy (hf_cont.mono hsub) ⟨hfx.le, hfy.le⟩
  refine ⟨z, ⟨hsub hz_mem, sub_eq_zero.mp hfz⟩, ?_⟩
  rintro w ⟨hw_mem, hfw⟩
  have hfw0 : f w = 0 := sub_eq_zero.mpr hfw
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · have := hf_mono hw_mem (hsub hz_mem) hlt; linarith
  · rfl
  · have := hf_mono (hsub hz_mem) hw_mem hgt; linarith

private lemma existsUnique_level_root {z₀ : ℝ} (i : ℕ) (hstart : (i : ℝ) * Real.pi / 2 < z₀) :
    ∃! z : ℝ, z ∈ Ioo ((i : ℝ) * Real.pi / 2) (min (((i : ℝ) + 1) * Real.pi / 2) z₀) ∧
      ((i % 2 = 0 ∧ Real.cos z ≠ 0 ∧ z * Real.tan z = Real.sqrt (z₀ ^ 2 - z ^ 2)) ∨
        (i % 2 = 1 ∧ Real.sin z ≠ 0 ∧ -z * Real.cot z = Real.sqrt (z₀ ^ 2 - z ^ 2))) := by
  rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
  · have hmod : (2 * n) % 2 = 0 := by omega
    have h1 : ((2 * n : ℕ) : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi := by push_cast; ring
    have h2 : (((2 * n : ℕ) : ℝ) + 1) * Real.pi / 2 = (n : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast; ring
    rw [h1] at hstart
    obtain ⟨z, ⟨hz_mem, hzeq⟩, huniq⟩ := existsUnique_even_root n hstart
    have hcos :=
      (cos_sin_signs_even_interval n ⟨hz_mem.1, lt_of_lt_of_le hz_mem.2 (min_le_left _ _)⟩).2.2.1
    refine ⟨z, ⟨by rw [h1, h2]; exact hz_mem, Or.inl ⟨hmod, hcos, hzeq⟩⟩, ?_⟩
    rintro w ⟨hw_mem, hw_cond⟩
    rw [h1, h2] at hw_mem
    rcases hw_cond with ⟨_, _, hweq⟩ | ⟨hbad, _, _⟩
    · exact huniq w ⟨hw_mem, hweq⟩
    · omega
  · have hmod : (2 * n + 1) % 2 = 1 := by omega
    have h1 : ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast; ring
    have h2 : (((2 * n + 1 : ℕ) : ℝ) + 1) * Real.pi / 2 = ((n : ℝ) + 1) * Real.pi := by
      push_cast; ring
    rw [h1] at hstart
    obtain ⟨z, ⟨hz_mem, hzeq⟩, huniq⟩ := existsUnique_odd_root n hstart
    have hsin :=
      (cos_sin_signs_odd_interval n ⟨hz_mem.1, lt_of_lt_of_le hz_mem.2 (min_le_left _ _)⟩).1
    refine ⟨z, ⟨by rw [h1, h2]; exact hz_mem, Or.inr ⟨hmod, hsin, hzeq⟩⟩, ?_⟩
    rintro w ⟨hw_mem, hw_cond⟩
    rw [h1, h2] at hw_mem
    rcases hw_cond with ⟨hbad, _, _⟩ | ⟨_, _, hweq⟩
    · omega
    · exact huniq w ⟨hw_mem, hweq⟩

private lemma root_mem_level_interval {z z₀ : ℝ} (hz : z ∈ Ioo 0 z₀)
    (hmatch : (Real.cos z ≠ 0 ∧ z * Real.tan z = Real.sqrt (z₀ ^ 2 - z ^ 2)) ∨
      (Real.sin z ≠ 0 ∧ -z * Real.cot z = Real.sqrt (z₀ ^ 2 - z ^ 2))) :
    let i := Nat.floor (2 * z / Real.pi)
    i < Nat.ceil (2 * z₀ / Real.pi) ∧
    z ∈ Ioo ((i : ℝ) * Real.pi / 2) (min (((i : ℝ) + 1) * Real.pi / 2) z₀) ∧
    ((i % 2 = 0 ∧ Real.cos z ≠ 0 ∧ z * Real.tan z = Real.sqrt (z₀ ^ 2 - z ^ 2)) ∨
      (i % 2 = 1 ∧ Real.sin z ≠ 0 ∧ -z * Real.cot z = Real.sqrt (z₀ ^ 2 - z ^ 2))) := by
  intro i
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad : 0 < Real.sqrt (z₀ ^ 2 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
  have hdiv_nonneg : 0 ≤ 2 * z / Real.pi :=
    div_nonneg (mul_nonneg zero_le_two hz.1.le) hpi.le
  have hfloor_le : (i : ℝ) ≤ 2 * z / Real.pi := Nat.floor_le hdiv_nonneg
  have hlt_succ : 2 * z / Real.pi < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle_z : (i : ℝ) * Real.pi / 2 ≤ z := by
    rw [le_div_iff₀ hpi] at hfloor_le; linarith
  have hz_lt : z < ((i : ℝ) + 1) * Real.pi / 2 := by
    rw [div_lt_iff₀ hpi] at hlt_succ; linarith
  have hne_left : z ≠ (i : ℝ) * Real.pi / 2 := by
    intro heq
    rcases Nat.even_or_odd' i with ⟨n, hi | hi⟩
    · have hz_eq : z = (n : ℝ) * Real.pi := by rw [heq, hi]; push_cast; ring
      rcases hmatch with ⟨_, htan⟩ | ⟨hsin, _⟩
      · conv_lhs at htan => rw [hz_eq]
        rw [Real.tan_eq_sin_div_cos, Real.sin_nat_mul_pi, zero_div, mul_zero] at htan
        linarith
      · rw [hz_eq, Real.sin_nat_mul_pi] at hsin; exact hsin rfl
    · have hz_eq : z = (n : ℝ) * Real.pi + Real.pi / 2 := by rw [heq, hi]; push_cast; ring
      rcases hmatch with ⟨hcos, _⟩ | ⟨_, hcot⟩
      · rw [hz_eq, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero] at hcos; exact hcos rfl
      · conv_lhs at hcot => rw [hz_eq]
        rw [Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi,
          neg_zero, zero_div, mul_zero] at hcot
        linarith
  have hlt_z : (i : ℝ) * Real.pi / 2 < z := lt_of_le_of_ne hle_z hne_left.symm
  have hi_lt_ceil : i < Nat.ceil (2 * z₀ / Real.pi) := by
    rw [Nat.lt_ceil]
    have : (i : ℝ) * Real.pi / 2 < z₀ := lt_trans hlt_z hz.2
    rw [lt_div_iff₀ hpi]
    linarith
  refine ⟨hi_lt_ceil, ⟨hlt_z, lt_min hz_lt hz.2⟩, ?_⟩
  rcases Nat.even_or_odd' i with ⟨n, hi | hi⟩
  · have hz_int : z ∈ Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2) := by
      constructor
      · rw [hi] at hlt_z; push_cast at hlt_z; linarith
      · rw [hi] at hz_lt; push_cast at hz_lt; linarith
    rcases hmatch with ⟨hcos, htan⟩ | ⟨_, hcot⟩
    · exact Or.inl ⟨by omega, hcos, htan⟩
    · have htan_pos := (cos_sin_signs_even_interval n hz_int).2.2.2
      have hcot_pos : 0 < Real.cot z := by
        rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos]
        exact inv_pos.mpr htan_pos
      nlinarith [hz.1]
  · have hz_int : z ∈ Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi) := by
      constructor
      · rw [hi] at hlt_z; push_cast at hlt_z; linarith
      · rw [hi] at hz_lt; push_cast at hz_lt; linarith
    rcases hmatch with ⟨_, htan⟩ | ⟨hsin, hcot⟩
    · have htan_neg := (cos_sin_signs_odd_interval n hz_int).2.2
      nlinarith [hz.1]
    · exact Or.inr ⟨by omega, hsin, hcot⟩

/-! ### Main Theorem -/

/-- For positive mass `m`, reduced Planck constant `ħ`, half-width `a`, and depth `V₀`, the
finite square well has finitely many bound-state energies in `(-V₀, 0)`. At each energy its
square-integrable solutions form the complex scalar multiples of a nonzero real, even or odd
function. The even and odd energies satisfy the respective trigonometric matching conditions,
with their poles excluded. There are `⌈2 z₀ / π⌉` energies, in successive open intervals of width
`π / 2` in `z`, with alternating parity starting even. The ground state is even, and a second
state exists exactly when `z₀ > π / 2`.

The bound-state predicate requires global continuous differentiability and differentiability of
the first derivative away from both interfaces; the Schrödinger equation is imposed only there.
For each fixed level, with `m`, `ħ`, and `a` fixed and depth tending to infinity, a depth-dependent
selection of that level has `z` tending to its upper interval endpoint and its energy above the
well bottom tending to the corresponding infinite-well energy. Level indices are zero-based.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III,
New Millennium Edition, Sections 16-5–16-6,
https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S6;
D. Tong, *Lectures on Quantum Mechanics*, Section 2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem finite_square_well_bound_states {m ħ a V₀ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hV₀ : 0 < V₀) :
    let S := finiteSquareWellEnergies m ħ a V₀
    let z₀ := finiteSquareWellDepthPhase m ħ a V₀
    let z := finiteSquareWellPhase m ħ a V₀
    let N := Nat.ceil (2 * z₀ / Real.pi)
    (∀ E ∈ S, E ∈ Ioo (-V₀) 0 ∧ z E ∈ Ioo 0 z₀) ∧
    (∀ E ∈ S, ∃ φ : ℝ → ℝ,
      IsFiniteSquareWellBoundState m ħ a V₀ E (fun x => (φ x : ℂ)) ∧
      (Function.Even φ ∨ Function.Odd φ) ∧
      ∀ ψ : ℝ → ℂ, IsFiniteSquareWellSolution m ħ a V₀ E ψ ↔
        ∃ c : ℂ, ψ = c • (fun x => (φ x : ℂ))) ∧
    (∀ E ∈ Ioo (-V₀) 0,
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ↔
        Real.cos (z E) ≠ 0 ∧ z E * Real.tan (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) ∧
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Odd ψ) ↔
        Real.sin (z E) ≠ 0 ∧ -(z E) * Real.cot (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2))) ∧
    (S.Finite ∧ S.ncard = N ∧ 1 ≤ N) ∧
    (∃ energies : Fin N → ℝ, StrictMono energies ∧ range energies = S ∧
      ∀ i : Fin N,
        z (energies i) ∈ Ioo ((i.val : ℝ) * Real.pi / 2)
          (((i.val : ℝ) + 1) * Real.pi / 2) ∧
        (i.val % 2 = 0 → ∃ ψ : ℝ → ℂ,
          IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Even ψ) ∧
        (i.val % 2 = 1 → ∃ ψ : ℝ → ℂ,
          IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Odd ψ)) ∧
    (∃ E ∈ S, (∀ E' ∈ S, E ≤ E') ∧ ∃ ψ : ℝ → ℂ,
      IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ∧
    ((∃ E₁ ∈ S, ∃ E₂ ∈ S, E₁ < E₂) ↔ Real.pi / 2 < z₀) ∧
    (∀ E ∈ S, E + V₀ = ħ ^ 2 * z E ^ 2 / (2 * m * a ^ 2)) ∧
    (∀ i : ℕ, ∃ energy : ℝ → ℝ,
      (∀ depth : ℝ, 0 < depth →
        i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) →
        energy depth ∈ finiteSquareWellEnergies m ħ a depth ∧
        finiteSquareWellPhase m ħ a depth (energy depth) ∈
          Ioo ((i : ℝ) * Real.pi / 2) (((i : ℝ) + 1) * Real.pi / 2) ∧
        energy depth + depth =
          ħ ^ 2 * finiteSquareWellPhase m ħ a depth (energy depth) ^ 2 / (2 * m * a ^ 2)) ∧
      Tendsto (fun depth => finiteSquareWellPhase m ħ a depth (energy depth)) atTop
        (𝓝 (((i : ℝ) + 1) * Real.pi / 2)) ∧
      Tendsto (fun depth => energy depth + depth) atTop
        (𝓝 (ħ ^ 2 * (((i : ℝ) + 1) * Real.pi / 2) ^ 2 / (2 * m * a ^ 2)))) := by
  intro S z₀ z N
  have hz₀_pos : 0 < z₀ := by
    simp only [z₀, finiteSquareWellDepthPhase]
    positivity
  have h1 : ∀ E ∈ S, E ∈ Ioo (-V₀) 0 ∧ z E ∈ Ioo 0 z₀ := by
    rintro E ⟨ψ, hbd⟩
    have hE := energy_bounds_of_boundState hm hħ ha hV₀ hbd
    exact ⟨hE, (phase_relations hm hħ ha hE).1⟩
  have h3 : ∀ E ∈ Ioo (-V₀) 0,
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ↔
        Real.cos (z E) ≠ 0 ∧ z E * Real.tan (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) ∧
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Odd ψ) ↔
        Real.sin (z E) ≠ 0 ∧ -(z E) * Real.cot (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) := by
    intro E hE
    obtain ⟨hz_mem, hka, hκa, _⟩ := phase_relations hm hħ ha hE
    let k := Real.sqrt (2 * m * (E + V₀)) / ħ
    let κ := Real.sqrt (-2 * m * E) / ħ
    have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.1])) hħ
    have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.2])) hħ
    constructor
    · constructor
      · rintro ⟨ψ, ⟨hne, hsol⟩, heven⟩
        obtain ⟨C, D, hrepr, hC, hD⟩ := solution_char_in_well hm hħ ha hE hsol
        have hD0 : D = 0 := by
          have h1 := hrepr (Real.pi / (2 * k))
          have h2 := hrepr (-(Real.pi / (2 * k)))
          have hev := heven (Real.pi / (2 * k))
          have hodd_val : ∀ x, ψ x - ψ (-x) = 2 * D * (oddEigenfun a k κ x : ℂ) := fun x => by
            rw [hrepr x, hrepr (-x), evenEigenfun_even a k κ x, oddEigenfun_odd a k κ ha x]
            push_cast; ring
          have hzero : ∀ x, D * (oddEigenfun a k κ x : ℂ) = 0 := fun x => by
            have h := hodd_val x
            rw [heven x, sub_self] at h
            have h20 : (2 : ℂ) * (D * (oddEigenfun a k κ x : ℂ)) = 0 := by linear_combination -h
            exact (mul_eq_zero.mp h20).resolve_left (by norm_num)
          by_contra hDne
          have hodd0 : ∀ x, oddEigenfun a k κ x = 0 := fun x =>
            Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (hzero x)).resolve_left hDne)
          have hsmall : min (a / 2) (Real.pi / (2 * k)) ∈ Ioo 0 a :=
            ⟨lt_min (by linarith) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
          have hsin0 := hodd0 (min (a / 2) (Real.pi / (2 * k)))
          simp only [oddEigenfun, abs_of_pos hsmall.1, hsmall.2.le, ↓reduceIte] at hsin0
          have harg : 0 < k * min (a / 2) (Real.pi / (2 * k)) ∧
              k * min (a / 2) (Real.pi / (2 * k)) < Real.pi := by
            refine ⟨mul_pos hk_pos hsmall.1, ?_⟩
            have hle : min (a / 2) (Real.pi / (2 * k)) ≤ Real.pi / (2 * k) := min_le_right _ _
            have h1 : k * min (a / 2) (Real.pi / (2 * k)) ≤ Real.pi / 2 := by
              calc
                k * min (a / 2) (Real.pi / (2 * k)) ≤ k * (Real.pi / (2 * k)) :=
                  mul_le_mul_of_nonneg_left hle hk_pos.le
                _ = Real.pi / 2 := by field_simp [hk_pos.ne']
            linarith [Real.pi_pos]
          exact (Real.sin_pos_of_pos_of_lt_pi harg.1 harg.2).ne' hsin0
        have hCne : C ≠ 0 := by
          intro hC0
          apply hne
          funext x; rw [hrepr x, hC0, hD0]; simp
        have hmatch_c := (mul_eq_zero.mp hC).resolve_left hCne
        have hmatch_r : k * Real.sin (k * a) - κ * Real.cos (k * a) = 0 :=
          Complex.ofReal_eq_zero.mp hmatch_c
        have hmatch_z : z E * Real.sin (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2) * Real.cos (z E) := by
          dsimp only [z, z₀]
          rw [← hκa, ← hka]
          nlinarith [hmatch_r]
        exact (even_match_iff_tan hz_mem.1 hz_mem.2).mp hmatch_z
      · intro htan
        have hmatch_z := (even_match_iff_tan hz_mem.1 hz_mem.2).mpr htan
        have hmatch_r : k * Real.sin (z E) = κ * Real.cos (z E) := by
          have : a * (k * Real.sin (z E)) = a * (κ * Real.cos (z E)) := by
            calc
              a * (k * Real.sin (z E)) = (k * a) * Real.sin (z E) := by ring
              _ = z E * Real.sin (z E) := by rw [hka]
              _ = Real.sqrt (z₀ ^ 2 - z E ^ 2) * Real.cos (z E) := hmatch_z
              _ = (κ * a) * Real.cos (z E) := by rw [hκa]
              _ = a * (κ * Real.cos (z E)) := by ring
          exact mul_left_cancel₀ ha.ne' this
        refine ⟨fun x => (evenEigenfun a k κ x : ℂ), evenEigenfun_boundState hm hħ ha hE hmatch_r,
          fun x => by simp [evenEigenfun_even a k κ x]⟩
    · constructor
      · rintro ⟨ψ, ⟨hne, hsol⟩, hodd⟩
        obtain ⟨C, D, hrepr, hC, hD⟩ := solution_char_in_well hm hħ ha hE hsol
        have hC0 : C = 0 := by
          have h0 := hrepr 0
          have hodd0 : ψ 0 = 0 := by
            have := hodd 0
            simp only [neg_zero] at this
            have h2 : (2 : ℂ) * ψ 0 = 0 := by linear_combination this
            exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
          rw [hodd0] at h0
          simp [evenEigenfun, oddEigenfun, ha.le] at h0
          exact h0.symm
        have hDne : D ≠ 0 := by
          intro hD0
          apply hne
          funext x; rw [hrepr x, hC0, hD0]; simp
        have hmatch_c := (mul_eq_zero.mp hD).resolve_left hDne
        have hmatch_r : k * Real.cos (k * a) + κ * Real.sin (k * a) = 0 :=
          Complex.ofReal_eq_zero.mp hmatch_c
        have hmatch_z : z E * Real.cos (z E) = -Real.sqrt (z₀ ^ 2 - z E ^ 2) * Real.sin (z E) := by
          dsimp only [z, z₀]
          rw [← hκa, ← hka]
          nlinarith [hmatch_r]
        exact (odd_match_iff_cot hz_mem.1 hz_mem.2).mp hmatch_z
      · intro hcot
        have hmatch_z := (odd_match_iff_cot hz_mem.1 hz_mem.2).mpr hcot
        have hmatch_r : k * Real.cos (z E) = -κ * Real.sin (z E) := by
          have : a * (k * Real.cos (z E)) = a * (-κ * Real.sin (z E)) := by
            calc
              a * (k * Real.cos (z E)) = (k * a) * Real.cos (z E) := by ring
              _ = z E * Real.cos (z E) := by rw [hka]
              _ = -Real.sqrt (z₀ ^ 2 - z E ^ 2) * Real.sin (z E) := hmatch_z
              _ = -(κ * a) * Real.sin (z E) := by rw [hκa]
              _ = a * (-κ * Real.sin (z E)) := by ring
          exact mul_left_cancel₀ ha.ne' this
        refine ⟨fun x => (oddEigenfun a k κ x : ℂ), oddEigenfun_boundState hm hħ ha hE hmatch_r,
          fun x => by simp [oddEigenfun_odd a k κ ha x]⟩
  have h2 : ∀ E ∈ S, ∃ φ : ℝ → ℝ,
      IsFiniteSquareWellBoundState m ħ a V₀ E (fun x => (φ x : ℂ)) ∧
      (Function.Even φ ∨ Function.Odd φ) ∧
      ∀ ψ : ℝ → ℂ, IsFiniteSquareWellSolution m ħ a V₀ E ψ ↔
        ∃ c : ℂ, ψ = c • (fun x => (φ x : ℂ)) := by
    intro E hES
    obtain ⟨ψ₀, hne₀, hsol₀⟩ := hES
    have hE := energy_bounds_of_boundState hm hħ ha hV₀ ⟨hne₀, hsol₀⟩
    obtain ⟨hz_mem, hka, hκa, _⟩ := phase_relations hm hħ ha hE
    let k := Real.sqrt (2 * m * (E + V₀)) / ħ
    let κ := Real.sqrt (-2 * m * E) / ħ
    have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.1])) hħ
    have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr (by nlinarith [hE.2])) hħ
    obtain ⟨C₀, D₀, hrepr₀, hC₀, hD₀⟩ := solution_char_in_well hm hħ ha hE hsol₀
    by_cases hCne : C₀ ≠ 0
    · have hmE : k * Real.sin (k * a) - κ * Real.cos (k * a) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hC₀).resolve_left hCne)
      have hmO_ne : k * Real.cos (k * a) + κ * Real.sin (k * a) ≠ 0 :=
        fun h => even_odd_not_both hk_pos hκ_pos ⟨hmE, h⟩
      have hbd := evenEigenfun_boundState hm hħ ha hE (by rw [← hka]; linarith)
      refine ⟨evenEigenfun a k κ, hbd, Or.inl (evenEigenfun_even a k κ), fun ψ => ?_⟩
      constructor
      · intro hsol
        obtain ⟨C, D, hrepr, _, hD⟩ := solution_char_in_well hm hħ ha hE hsol
        have hD0 : D = 0 :=
          (mul_eq_zero.mp hD).resolve_right (Complex.ofReal_ne_zero.mpr hmO_ne)
        refine ⟨C, funext fun x => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hrepr x, hD0, zero_mul, add_zero]
      · rintro ⟨c, rfl⟩
        exact solution_smul_closed c hbd.2
    · push Not at hCne
      have hDne : D₀ ≠ 0 := by
        intro hD0; apply hne₀; funext x; rw [hrepr₀ x, hCne, hD0]; simp
      have hmO : k * Real.cos (k * a) + κ * Real.sin (k * a) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hD₀).resolve_left hDne)
      have hmE_ne : k * Real.sin (k * a) - κ * Real.cos (k * a) ≠ 0 :=
        fun h => even_odd_not_both hk_pos hκ_pos ⟨h, hmO⟩
      have hbd := oddEigenfun_boundState hm hħ ha hE (by rw [← hka]; linarith)
      refine ⟨oddEigenfun a k κ, hbd, Or.inr (oddEigenfun_odd a k κ ha), fun ψ => ?_⟩
      constructor
      · intro hsol
        obtain ⟨C, D, hrepr, hC, _⟩ := solution_char_in_well hm hħ ha hE hsol
        have hC0 : C = 0 :=
          (mul_eq_zero.mp hC).resolve_right (Complex.ofReal_ne_zero.mpr hmE_ne)
        refine ⟨D, funext fun x => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hrepr x, hC0, zero_mul, zero_add]
      · rintro ⟨c, rfl⟩
        exact solution_smul_closed c hbd.2
  have hmem_S_iff : ∀ E ∈ Ioo (-V₀) 0,
      E ∈ S ↔
        (Real.cos (z E) ≠ 0 ∧ z E * Real.tan (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) ∨
        (Real.sin (z E) ≠ 0 ∧ -(z E) * Real.cot (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) := by
    intro E hE
    constructor
    · intro hES
      obtain ⟨φ, hbd, hpar, _⟩ := h2 E hES
      rcases hpar with hev | hod
      · exact Or.inl ((h3 E hE).1.mp ⟨fun x => (φ x : ℂ), hbd, fun x => by simp [hev x]⟩)
      · exact Or.inr ((h3 E hE).2.mp ⟨fun x => (φ x : ℂ), hbd, fun x => by simp [hod x]⟩)
    · rintro (h | h)
      · obtain ⟨ψ, hbd, _⟩ := (h3 E hE).1.mpr h
        exact ⟨ψ, hbd⟩
      · obtain ⟨ψ, hbd, _⟩ := (h3 E hE).2.mpr h
        exact ⟨ψ, hbd⟩
  have hE_of_z : ∀ w ∈ Ioo 0 z₀,
      let E := ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) - V₀
      E ∈ Ioo (-V₀) 0 ∧ z E = w := by
    intro w hw E
    have hE1 : -V₀ < E := by
      simp only [E]
      have : 0 < ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) := by
        have := hw.1; positivity
      linarith
    have hE2 : E < 0 := by
      simp only [E]
      have hsq : w ^ 2 < z₀ ^ 2 := sq_lt_sq' (by linarith [hw.1, hz₀_pos]) hw.2
      have hz₀2 : ħ ^ 2 * z₀ ^ 2 / (2 * m * a ^ 2) = V₀ := by
        simp only [z₀, finiteSquareWellDepthPhase]
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hm.ne', hħ.ne', ha.ne']
      have hlt : ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) < ħ ^ 2 * z₀ ^ 2 / (2 * m * a ^ 2) := by
        gcongr
      linarith
    have hzE : z E = w := by
      simp only [z, finiteSquareWellPhase, E]
      have harg : 2 * m * (ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) - V₀ + V₀) = (ħ * w / a) ^ 2 := by
        field_simp [hm.ne', ha.ne']
        ring
      rw [harg, Real.sqrt_sq (by have := hw.1; positivity)]
      field_simp [hħ.ne', ha.ne']
    exact ⟨⟨hE1, hE2⟩, hzE⟩
  have hlevel : ∀ i : Fin N, ∃! E ∈ S,
      z E ∈ Ioo ((i.val : ℝ) * Real.pi / 2) (((i.val : ℝ) + 1) * Real.pi / 2) := by
    intro i
    have hstart : (i.val : ℝ) * Real.pi / 2 < z₀ := by
      have hi : (i.val : ℝ) < 2 * z₀ / Real.pi := Nat.lt_ceil.mp i.isLt
      rw [lt_div_iff₀ Real.pi_pos] at hi
      linarith
    obtain ⟨w, ⟨hw_mem, hw_cond⟩, hw_uniq⟩ := existsUnique_level_root i.val hstart
    have hw_in : w ∈ Ioo 0 z₀ :=
      ⟨lt_of_le_of_lt (by positivity) hw_mem.1, lt_of_lt_of_le hw_mem.2 (min_le_right _ _)⟩
    let E := ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) - V₀
    obtain ⟨hE_in, hzE⟩ := hE_of_z w hw_in
    have hES : E ∈ S := by
      rw [hmem_S_iff E hE_in, hzE]
      rcases hw_cond with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    refine ⟨E, ⟨hES, by rw [hzE]; exact ⟨hw_mem.1, lt_of_lt_of_le hw_mem.2 (min_le_left _ _)⟩⟩, ?_⟩
    rintro E' ⟨hE'S, hzE'_mem⟩
    have hE'in := (h1 E' hE'S).1
    have hzE'in := (h1 E' hE'S).2
    have hmatch' := (hmem_S_iff E' hE'in).mp hE'S
    have hfloor := root_mem_level_interval hzE'in hmatch'
    have hidx : Nat.floor (2 * z E' / Real.pi) = i.val := by
      rw [Nat.floor_eq_iff (by have := hzE'in.1; positivity)]
      constructor
      · rw [le_div_iff₀ Real.pi_pos]; linarith [hzE'_mem.1]
      · rw [div_lt_iff₀ Real.pi_pos]; linarith [hzE'_mem.2]
    have hw_eq : z E' = w := by
      apply hw_uniq (z E')
      rw [hidx] at hfloor
      exact ⟨hfloor.2.1, hfloor.2.2⟩
    have hEV1 := (phase_relations hm hħ ha hE'in).2.2.2
    have hEV2 := (phase_relations hm hħ ha hE_in).2.2.2
    dsimp only [z] at hw_eq hzE
    rw [hw_eq, ← hzE] at hEV1
    linarith
  choose energies henergies_prop henergies_uniq using hlevel
  have henergies_mono : StrictMono energies := by
    intro i j hij
    have hi := (henergies_prop i).2
    have hj := (henergies_prop j).2
    have hlt_z : z (energies i) < z (energies j) := by
      have hstep : ((i.val : ℝ) + 1) * Real.pi / 2 ≤ (j.val : ℝ) * Real.pi / 2 := by
        have hnat : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
        nlinarith [Real.pi_pos]
      linarith [hi.2, hj.1]
    have hEi := (h1 (energies i) (henergies_prop i).1).1
    have hEj := (h1 (energies j) (henergies_prop j).1).1
    have hzi := (h1 (energies i) (henergies_prop i).1).2
    have hzj := (h1 (energies j) (henergies_prop j).1).2
    have hEVi := (phase_relations hm hħ ha hEi).2.2.2
    have hEVj := (phase_relations hm hħ ha hEj).2.2.2
    have hsq : z (energies i) ^ 2 < z (energies j) ^ 2 :=
      sq_lt_sq' (by linarith [hzi.1, hzj.1]) hlt_z
    have hlt_EV : ħ ^ 2 * z (energies i) ^ 2 / (2 * m * a ^ 2) <
        ħ ^ 2 * z (energies j) ^ 2 / (2 * m * a ^ 2) := by
      gcongr
    linarith
  have henergies_range : range energies = S := by
    ext E
    constructor
    · rintro ⟨i, rfl⟩
      exact (henergies_prop i).1
    · intro hES
      have hEin := (h1 E hES).1
      have hzEin := (h1 E hES).2
      have hmatch := (hmem_S_iff E hEin).mp hES
      have hfloor := root_mem_level_interval hzEin hmatch
      let i : Fin N := ⟨Nat.floor (2 * z E / Real.pi), hfloor.1⟩
      refine ⟨i, (henergies_uniq i E ⟨hES, ⟨hfloor.2.1.1,
        lt_of_lt_of_le hfloor.2.1.2 (min_le_left _ _)⟩⟩).symm⟩
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    simp only [N, ne_eq, Nat.ceil_eq_zero, not_le]
    positivity)
  have h4 : S.Finite ∧ S.ncard = N ∧ 1 ≤ N := by
    rw [← henergies_range]
    refine ⟨finite_range energies, ?_, hN_pos⟩
    rw [Set.ncard_range_of_injective henergies_mono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have h5_par : ∀ i : Fin N,
      z (energies i) ∈ Ioo ((i.val : ℝ) * Real.pi / 2) (((i.val : ℝ) + 1) * Real.pi / 2) ∧
      (i.val % 2 = 0 → ∃ ψ : ℝ → ℂ,
        IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Even ψ) ∧
      (i.val % 2 = 1 → ∃ ψ : ℝ → ℂ,
        IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Odd ψ) := by
    intro i
    have hES := (henergies_prop i).1
    have hmem := (henergies_prop i).2
    have hEin := (h1 (energies i) hES).1
    have hzEin := (h1 (energies i) hES).2
    have hfloor := root_mem_level_interval hzEin ((hmem_S_iff _ hEin).mp hES)
    have hidx : Nat.floor (2 * z (energies i) / Real.pi) = i.val := by
      rw [Nat.floor_eq_iff (by have := hzEin.1; positivity)]
      exact ⟨by rw [le_div_iff₀ Real.pi_pos]; linarith [hmem.1],
        by rw [div_lt_iff₀ Real.pi_pos]; linarith [hmem.2]⟩
    rw [hidx] at hfloor
    refine ⟨hmem, fun hev => ?_, fun hod => ?_⟩
    · rcases hfloor.2.2 with ⟨_, hcos, htan⟩ | ⟨hbad, _, _⟩
      · exact (h3 _ hEin).1.mpr ⟨hcos, htan⟩
      · omega
    · rcases hfloor.2.2 with ⟨hbad, _, _⟩ | ⟨_, hsin, hcot⟩
      · omega
      · exact (h3 _ hEin).2.mpr ⟨hsin, hcot⟩
  have h6 : ∃ E ∈ S, (∀ E' ∈ S, E ≤ E') ∧ ∃ ψ : ℝ → ℂ,
      IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ := by
    let i0 : Fin N := ⟨0, hN_pos⟩
    refine ⟨energies i0, (henergies_prop i0).1, fun E' hE' => ?_, (h5_par i0).2.1 rfl⟩
    rw [← henergies_range] at hE'
    obtain ⟨j, rfl⟩ := hE'
    exact henergies_mono.monotone (show i0 ≤ j from Nat.zero_le _)
  have h7 : (∃ E₁ ∈ S, ∃ E₂ ∈ S, E₁ < E₂) ↔ Real.pi / 2 < z₀ := by
    have h2N : 2 ≤ N ↔ Real.pi / 2 < z₀ := by
      have h1 : 2 ≤ N ↔ 1 < N := by omega
      rw [h1]
      simp only [N, Nat.lt_ceil, Nat.cast_one]
      rw [lt_div_iff₀ Real.pi_pos]
      constructor <;> intro h <;> linarith
    rw [← h2N]
    constructor
    · rintro ⟨E₁, hE₁, E₂, hE₂, hlt⟩
      rw [← henergies_range] at hE₁ hE₂
      obtain ⟨i, rfl⟩ := hE₁
      obtain ⟨j, rfl⟩ := hE₂
      have hij : i < j := henergies_mono.lt_iff_lt.mp hlt
      have : i.val < j.val := hij
      omega
    · intro h2le
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      exact ⟨energies i0, (henergies_prop i0).1, energies i1, (henergies_prop i1).1,
        henergies_mono (show i0 < i1 from Nat.zero_lt_one)⟩
  have h8 : ∀ E ∈ S, E + V₀ = ħ ^ 2 * z E ^ 2 / (2 * m * a ^ 2) := fun E hES =>
    (phase_relations hm hħ ha (h1 E hES).1).2.2.2
  have h9 : ∀ i : ℕ, ∃ energy : ℝ → ℝ,
      (∀ depth : ℝ, 0 < depth →
        i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) →
        energy depth ∈ finiteSquareWellEnergies m ħ a depth ∧
        finiteSquareWellPhase m ħ a depth (energy depth) ∈
          Ioo ((i : ℝ) * Real.pi / 2) (((i : ℝ) + 1) * Real.pi / 2) ∧
        energy depth + depth =
          ħ ^ 2 * finiteSquareWellPhase m ħ a depth (energy depth) ^ 2 / (2 * m * a ^ 2)) ∧
      Tendsto (fun depth => finiteSquareWellPhase m ħ a depth (energy depth)) atTop
        (𝓝 (((i : ℝ) + 1) * Real.pi / 2)) ∧
      Tendsto (fun depth => energy depth + depth) atTop
        (𝓝 (ħ ^ 2 * (((i : ℝ) + 1) * Real.pi / 2) ^ 2 / (2 * m * a ^ 2))) := by
    intro i
    have hchoose : ∀ depth : ℝ, ∃ E : ℝ,
        (0 < depth →
          i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) →
          E ∈ finiteSquareWellEnergies m ħ a depth ∧
          finiteSquareWellPhase m ħ a depth E ∈
            Ioo ((i : ℝ) * Real.pi / 2) (((i : ℝ) + 1) * Real.pi / 2) ∧
          E + depth =
            ħ ^ 2 * finiteSquareWellPhase m ħ a depth E ^ 2 / (2 * m * a ^ 2) ∧
          ((i % 2 = 0 ∧ Real.cos (finiteSquareWellPhase m ħ a depth E) ≠ 0 ∧
              finiteSquareWellPhase m ħ a depth E *
                Real.tan (finiteSquareWellPhase m ħ a depth E) =
                Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 -
                  finiteSquareWellPhase m ħ a depth E ^ 2)) ∨
            (i % 2 = 1 ∧ Real.sin (finiteSquareWellPhase m ħ a depth E) ≠ 0 ∧
              -(finiteSquareWellPhase m ħ a depth E) *
                Real.cot (finiteSquareWellPhase m ħ a depth E) =
                Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 -
                  finiteSquareWellPhase m ħ a depth E ^ 2)))) := by
      intro depth
      by_cases hcond : 0 < depth ∧
          i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi)
      · obtain ⟨hd_pos, hi_lt⟩ := hcond
        let z0d := finiteSquareWellDepthPhase m ħ a depth
        have hstart : (i : ℝ) * Real.pi / 2 < z0d := by
          have hi : (i : ℝ) < 2 * z0d / Real.pi := Nat.lt_ceil.mp hi_lt
          rw [lt_div_iff₀ Real.pi_pos] at hi; linarith
        obtain ⟨w, ⟨hw_mem, hw_cond⟩, _⟩ := existsUnique_level_root i hstart
        have hw_in : w ∈ Ioo 0 z0d :=
          ⟨lt_of_le_of_lt (by positivity) hw_mem.1, lt_of_lt_of_le hw_mem.2 (min_le_right _ _)⟩
        let E := ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) - depth
        have hE1 : -depth < E := by
          simp only [E]; have := hw_in.1
          have : 0 < ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) := by positivity
          linarith
        have hE2 : E < 0 := by
          simp only [E]
          have hz0d_pos : 0 < z0d := by simp only [z0d, finiteSquareWellDepthPhase]; positivity
          have hsq : w ^ 2 < z0d ^ 2 := sq_lt_sq' (by linarith [hw_in.1, hz0d_pos]) hw_in.2
          have hz0d2 : ħ ^ 2 * z0d ^ 2 / (2 * m * a ^ 2) = depth := by
            simp only [z0d, finiteSquareWellDepthPhase]
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hm.ne', hħ.ne', ha.ne']
          have hlt : ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) < ħ ^ 2 * z0d ^ 2 / (2 * m * a ^ 2) := by
            gcongr
          linarith
        have hzE : finiteSquareWellPhase m ħ a depth E = w := by
          simp only [finiteSquareWellPhase, E]
          have harg :
              2 * m * (ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2) - depth + depth) = (ħ * w / a) ^ 2 := by
            field_simp [hm.ne', ha.ne']
            ring
          rw [harg, Real.sqrt_sq (by have := hw_in.1; positivity)]
          field_simp [hħ.ne', ha.ne']
        have hE_in : E ∈ Ioo (-depth) 0 := ⟨hE1, hE2⟩
        obtain ⟨_, hka, hκa, hEV⟩ := phase_relations hm hħ ha hE_in
        have hES : E ∈ finiteSquareWellEnergies m ħ a depth := by
          rcases hw_cond with ⟨_, hcos, htan⟩ | ⟨_, hsin, hcot⟩
          · have hmz := (even_match_iff_tan hw_in.1 hw_in.2).mpr ⟨hcos, htan⟩
            have hmr :
                Real.sqrt (2 * m * (E + depth)) / ħ *
                  Real.sin (finiteSquareWellPhase m ħ a depth E) =
                Real.sqrt (-2 * m * E) / ħ * Real.cos (finiteSquareWellPhase m ħ a depth E) := by
              have : a * (Real.sqrt (2 * m * (E + depth)) / ħ * Real.sin w) =
                  a * (Real.sqrt (-2 * m * E) / ħ * Real.cos w) := by
                calc
                  a * (Real.sqrt (2 * m * (E + depth)) / ħ * Real.sin w)
                      = (Real.sqrt (2 * m * (E + depth)) / ħ * a) * Real.sin w := by ring
                  _ = w * Real.sin w := by rw [hka, hzE]
                  _ = Real.sqrt (z0d ^ 2 - w ^ 2) * Real.cos w := hmz
                  _ = (Real.sqrt (-2 * m * E) / ħ * a) * Real.cos w := by rw [hκa, hzE]
                  _ = a * (Real.sqrt (-2 * m * E) / ħ * Real.cos w) := by ring
              rw [hzE]; exact mul_left_cancel₀ ha.ne' this
            exact ⟨_, evenEigenfun_boundState hm hħ ha hE_in hmr⟩
          · have hmz := (odd_match_iff_cot hw_in.1 hw_in.2).mpr ⟨hsin, hcot⟩
            have hmr :
                Real.sqrt (2 * m * (E + depth)) / ħ *
                  Real.cos (finiteSquareWellPhase m ħ a depth E) =
                -(Real.sqrt (-2 * m * E) / ħ) * Real.sin (finiteSquareWellPhase m ħ a depth E) := by
              have : a * (Real.sqrt (2 * m * (E + depth)) / ħ * Real.cos w) =
                  a * (-(Real.sqrt (-2 * m * E) / ħ) * Real.sin w) := by
                calc
                  a * (Real.sqrt (2 * m * (E + depth)) / ħ * Real.cos w)
                      = (Real.sqrt (2 * m * (E + depth)) / ħ * a) * Real.cos w := by ring
                  _ = w * Real.cos w := by rw [hka, hzE]
                  _ = -Real.sqrt (z0d ^ 2 - w ^ 2) * Real.sin w := hmz
                  _ = -(Real.sqrt (-2 * m * E) / ħ * a) * Real.sin w := by rw [hκa, hzE]
                  _ = a * (-(Real.sqrt (-2 * m * E) / ħ) * Real.sin w) := by ring
              rw [hzE]; exact mul_left_cancel₀ ha.ne' this
            exact ⟨_, oddEigenfun_boundState hm hħ ha hE_in hmr⟩
        refine ⟨E, fun _ _ => ⟨hES, ?_, hEV, ?_⟩⟩
        · rw [hzE]; exact ⟨hw_mem.1, lt_of_lt_of_le hw_mem.2 (min_le_left _ _)⟩
        · rw [hzE]; exact hw_cond
      · exact ⟨0, fun hd hi => absurd ⟨hd, hi⟩ hcond⟩
    choose energy henergy using hchoose
    have htend_z0 :
        Tendsto (fun depth : ℝ => finiteSquareWellDepthPhase m ħ a depth) atTop atTop := by
      simp only [finiteSquareWellDepthPhase]
      have h1 : Tendsto (fun depth : ℝ => Real.sqrt (2 * m * depth)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      exact (Tendsto.const_mul_atTop ha h1).atTop_div_const hħ
    have htend_z : Tendsto (fun depth => finiteSquareWellPhase m ħ a depth (energy depth)) atTop
        (𝓝 (((i : ℝ) + 1) * Real.pi / 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ := min (ε / 2) (Real.pi / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      let zstar := ((i : ℝ) + 1) * Real.pi / 2 - δ
      have hzstar_in : zstar ∈ Ioo ((i : ℝ) * Real.pi / 2) (((i : ℝ) + 1) * Real.pi / 2) := by
        constructor
        · have : δ ≤ Real.pi / 4 := min_le_right _ _
          simp only [zstar]; linarith [Real.pi_pos]
        · simp only [zstar]; linarith
      let M_val : ℝ := if i % 2 = 0 then zstar * Real.tan zstar else -zstar * Real.cot zstar
      let Z_req : ℝ := max (((i : ℝ) + 1) * Real.pi / 2 + 1) (|M_val| + zstar + 1)
      obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp
        ((htend_z0.eventually (eventually_gt_atTop Z_req)).and (eventually_gt_atTop (0 : ℝ)))
      refine ⟨D, fun depth hdepth => ?_⟩
      obtain ⟨hz0_gt, hd_pos⟩ := hD depth hdepth
      have hZ1 : ((i : ℝ) + 1) * Real.pi / 2 + 1 ≤ Z_req := le_max_left _ _
      have hZ2 : |M_val| + zstar + 1 ≤ Z_req := le_max_right _ _
      have hi_lt : i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) := by
        rw [Nat.lt_ceil, lt_div_iff₀ Real.pi_pos]
        linarith [Real.pi_pos]
      obtain ⟨_, hz_mem, _, hcond⟩ := henergy depth hd_pos hi_lt
      have hrad_gt :
          M_val < Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 - zstar ^ 2) := by
        have hM_le : M_val ≤ |M_val| := le_abs_self _
        have hpos_m : 0 < |M_val| + 1 := by linarith [abs_nonneg M_val]
        have hsq : (|M_val| + 1) ^ 2 < finiteSquareWellDepthPhase m ħ a depth ^ 2 - zstar ^ 2 := by
          have hzstar_pos : 0 < zstar := lt_of_le_of_lt (by positivity) hzstar_in.1
          nlinarith [abs_nonneg M_val]
        have hlt_sq := Real.sqrt_lt_sqrt (by positivity) hsq
        rw [Real.sqrt_sq hpos_m.le] at hlt_sq
        linarith
      have hlt_zstar : zstar < finiteSquareWellPhase m ħ a depth (energy depth) := by
        by_contra hle
        push Not at hle
        rcases Nat.even_or_odd' i with ⟨n, hi | hi⟩
        · have hmod : i % 2 = 0 := by omega
          rcases hcond with ⟨_, _, htan⟩ | ⟨hbad, _, _⟩
          · have hzstar_int :
                zstar ∈ Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2) := by
              rw [hi] at hzstar_in; push_cast at hzstar_in
              exact ⟨by linarith [hzstar_in.1], by linarith [hzstar_in.2]⟩
            have hz_int : finiteSquareWellPhase m ħ a depth (energy depth) ∈
                Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2) := by
              rw [hi] at hz_mem; push_cast at hz_mem
              exact ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
            have hmono := (strictMonoOn_z_tan n).monotoneOn hz_int hzstar_int hle
            have hsqrt_le : Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 - zstar ^ 2) ≤
                Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 -
                  finiteSquareWellPhase m ħ a depth (energy depth) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hz_pos : 0 < finiteSquareWellPhase m ħ a depth (energy depth) :=
                lt_of_le_of_lt (by positivity) hz_mem.1
              nlinarith
            simp only [M_val, hmod, ↓reduceIte] at hrad_gt
            linarith
          · omega
        · have hmod : i % 2 = 1 := by omega
          rcases hcond with ⟨hbad, _, _⟩ | ⟨_, _, hcot⟩
          · omega
          · have hzstar_int :
                zstar ∈ Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi) := by
              rw [hi] at hzstar_in; push_cast at hzstar_in
              exact ⟨by linarith [hzstar_in.1], by linarith [hzstar_in.2]⟩
            have hz_int : finiteSquareWellPhase m ħ a depth (energy depth) ∈
                Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi) := by
              rw [hi] at hz_mem; push_cast at hz_mem
              exact ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
            have hmono := (strictMonoOn_neg_z_cot n).monotoneOn hz_int hzstar_int hle
            have hsqrt_le : Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 - zstar ^ 2) ≤
                Real.sqrt (finiteSquareWellDepthPhase m ħ a depth ^ 2 -
                  finiteSquareWellPhase m ħ a depth (energy depth) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hz_pos : 0 < finiteSquareWellPhase m ħ a depth (energy depth) :=
                lt_of_le_of_lt (by positivity) hz_mem.1
              nlinarith
            have hnot0 : ¬ i % 2 = 0 := by omega
            simp only [M_val, hnot0, ↓reduceIte] at hrad_gt
            linarith
      rw [Real.dist_eq, abs_of_neg (by linarith [hz_mem.2])]
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      simp only [zstar] at hlt_zstar
      linarith
    have htend_E : Tendsto (fun depth => energy depth + depth) atTop
        (𝓝 (ħ ^ 2 * (((i : ℝ) + 1) * Real.pi / 2) ^ 2 / (2 * m * a ^ 2))) := by
      have hcont : Continuous (fun w : ℝ => ħ ^ 2 * w ^ 2 / (2 * m * a ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).div_const _
      have hlim := (hcont.continuousAt.tendsto).comp htend_z
      refine hlim.congr' ?_
      filter_upwards [(htend_z0.eventually (eventually_gt_atTop ((i : ℝ) * Real.pi / 2 + 1))).and
        (eventually_gt_atTop (0 : ℝ))] with depth ⟨hz0_gt, hd_pos⟩
      have hi_lt : i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) := by
        rw [Nat.lt_ceil, lt_div_iff₀ Real.pi_pos]
        linarith [Real.pi_pos]
      exact (henergy depth hd_pos hi_lt).2.2.1.symm
    exact ⟨energy, fun depth hd hi =>
      let ⟨h1', h2', h3', _⟩ := henergy depth hd hi
      ⟨h1', h2', h3'⟩, htend_z, htend_E⟩
  exact ⟨h1, h2, h3, h4, ⟨energies, henergies_mono, henergies_range, h5_par⟩, h6, h7, h8, h9⟩

end WantedExt.Physics

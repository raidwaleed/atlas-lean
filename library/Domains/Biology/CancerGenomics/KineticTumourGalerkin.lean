/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Galerkin projection for the kinetic tumour model

Project the density and its probability flux before taking the conservation-law derivatives.
This avoids commuting a spatial derivative with an integral over the uncertain parameters.
-/

open MeasureTheory Filter Topology Set Real
open Domains.Biology.CancerGenomics.KineticTumourGrowth
open Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck

namespace Domains.Biology.CancerGenomics.KineticTumourGalerkin

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {M : ℕ}
  {Ψ : Fin (M + 1) → Z → ℝ}

-- Testing a weighted expansion plus an unweighted one leaves only one unweighted mode.
private lemma projectCombination (k : Fin (M + 1)) (w : Z → ℝ) (u v : Fin (M + 1) → ℝ)
    (hi : ∀ h, Integrable (fun z => Ψ k z * Ψ h z) ρ)
    (ho : ∀ h, ∫ z, Ψ k z * Ψ h z ∂ρ = if k = h then 1 else 0)
    (hw : ∀ h, Integrable (fun z => w z * (Ψ k z * Ψ h z)) ρ) :
    let test := fun z => Ψ k z * (w z * (∑ h, u h * Ψ h z) + ∑ h, v h * Ψ h z)
    Integrable test ρ ∧
      (∫ z, test z ∂ρ) = (∑ h, (∫ z, w z * (Ψ k z * Ψ h z) ∂ρ) * u h) + v k := by
  let term := fun h z => w z * (Ψ k z * Ψ h z) * u h + Ψ k z * Ψ h z * v h
  have ht (h) : Integrable (term h) ρ := ((hw h).mul_const _).add ((hi h).mul_const _)
  have heq (z) : Ψ k z * (w z * (∑ h, u h * Ψ h z) + ∑ h, v h * Ψ h z) =
      ∑ h, term h z := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    dsimp [term]
    ring
  dsimp only
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun h _ => ht h), ?_⟩
  rw [integral_finsetSum _ (fun h _ => ht h)]
  have hterm (h) : (∫ z, term h z ∂ρ) =
      (∫ z, w z * (Ψ k z * Ψ h z) ∂ρ) * u h + (if k = h then 1 else 0) * v h := by
    dsimp only [term]
    rw [integral_add ((hw h).mul_const (u h)) ((hi h).mul_const (v h)),
      integral_mul_const, integral_mul_const, ho]
  simp_rw [hterm]
  simp [Finset.sum_add_distrib, ite_mul]

-- Differentiate the actual finite expansion in the model flux, including the factor x².
private lemma projectFlux (k : Fin (M + 1)) (μ xL δ : Z → ℝ) (σ x : ℝ)
    (f : Fin (M + 1) → ℝ → ℝ) (hf : ∀ h, DifferentiableAt ℝ (f h) x)
    (hi : ∀ h, Integrable (fun z => Ψ k z * Ψ h z) ρ)
    (ho : ∀ h, ∫ z, Ψ k z * Ψ h z ∂ρ = if k = h then 1 else 0)
    (hw : ∀ h, Integrable (fun z =>
      (-x * transition (μ z) (δ z) (x / xL z)) * (Ψ k z * Ψ h z)) ρ) :
    let test := fun z => Ψ k z * flux (μ z) σ (xL z) (δ z) (fun y => ∑ h, f h y * Ψ h z) x
    Integrable test ρ ∧ (∫ z, test z ∂ρ) =
      (∑ h, ((∫ z, (-x * transition (μ z) (δ z) (x / xL z)) * (Ψ k z * Ψ h z) ∂ρ) +
        σ ^ 2 * x * (if k = h then 1 else 0)) * f h x) + σ ^ 2 * x ^ 2 / 2 * deriv (f k) x := by
  let w := fun z => -x * transition (μ z) (δ z) (x / xL z)
  let v := fun h => σ ^ 2 * x * f h x + σ ^ 2 * x ^ 2 / 2 * deriv (f h) x
  have hv := projectCombination k w (fun h => f h x) v hi ho hw
  have hflux (z : Z) : flux (μ z) σ (xL z) (δ z) (fun y => ∑ h, f h y * Ψ h z) x =
      w z * (∑ h, f h x * Ψ h z) + ∑ h, v h * Ψ h z := by
    have hsum : HasDerivAt (fun y => ∑ h, f h y * Ψ h z) (∑ h, deriv (f h) x * Ψ h z) x :=
      HasDerivAt.fun_sum fun h _ => (hf h).hasDerivAt.mul_const (Ψ h z)
    have hprod : HasDerivAt (fun y => y ^ 2 * ∑ h, f h y * Ψ h z)
        (2 * x * (∑ h, f h x * Ψ h z) + x ^ 2 * ∑ h, deriv (f h) x * Ψ h z) x :=
      ((hasDerivAt_pow 2 x).mul hsum).congr_deriv (by simp)
    rw [flux, hprod.deriv]
    simp only [w, v, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  dsimp only
  simp_rw [hflux]
  refine ⟨hv.1, hv.2.trans ?_⟩
  simp only [v, w, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

-- Recover an antiderivative, with its additive constant fixed by the normalised density.
private lemma equilibriumPrimitive {μ σ xL δ : ℝ} {f : ℝ → ℝ} (hσ : σ ≠ 0)
    (hf : IsNoFluxEquilibrium μ σ xL δ f) (hp : ∀ x, 0 < x → 0 < f x)
    (hj : ∀ x, 0 < x → flux μ σ xL δ f x = 0) :
    ∃ W : ℝ → ℝ, ∀ x, 0 < x →
      HasDerivAt W (2 * transition μ δ (x / xL) / (σ ^ 2 * x)) x ∧ f x = exp (W x) / x ^ 2 := by
  refine ⟨fun y => log (y ^ 2 * f y), fun x hx => ?_⟩
  have hpos := hp x hx
  have hx2 : 0 < x ^ 2 * f x := by positivity
  have hdiff := (hf.differentiableOn x hx).differentiableAt (Ioi_mem_nhds hx)
  have hd : DifferentiableAt ℝ (fun y => y ^ 2 * f y) x := (differentiableAt_pow 2).mul hdiff
  constructor
  · refine (hd.hasDerivAt.log hx2.ne').congr_deriv ?_
    have hzero := hj x hx
    unfold flux at hzero
    apply (div_eq_div_iff hx2.ne' (by positivity : σ ^ 2 * x ≠ 0)).mpr
    linear_combination 2 * x * hzero
  · rw [exp_log hx2, mul_div_cancel_left₀ _ (by positivity : x ^ 2 ≠ 0)]

/-- **Kinetic tumour growth with clinical uncertainty: weak limit, equilibria and Galerkin
projection.** Let the clinical parameter range over a set of real vectors, with growth rate
`0 < μ(z) < 1`, carrying volume `xL(z) > 0` and common noise level `σ ≠ 0`.

* At fixed `z`, set `y = x/xL(z)` for `x > 0`. The drift is `Φ x`, with
  `Φ = μ(z) (1 - y^δ)/(2δ)` for `δ ≠ 0`. This gives a linear term and a power `x^(δ+1)`
  for `-1 ≤ δ < 0`; the transition tends to `-(μ(z)/2) log y` as `δ → 0`.
* For each parameter and exponent, the collision increment tested against `φ` and integrated
  against a nonnegative density `f` on `x > 0`, divided by `ε`, tends to the integral of
  `Φ x φ' + (σ²/2) x² φ''` against `f`. The test has bounded first and second derivatives and
  Lipschitz second derivative. The measurable transition divided by `ε` tends pointwise to `Φ`
  and is bounded in absolute value by `g`. The density is measurable and
  `(x g + x² g² + x³ g³ + x² + x³) f` is integrable. The noise laws have mean zero, second
  moment `ε σ²` and finite absolute third moment of order `o(ε)` as `ε → 0⁺`.
* On `-1 ≤ δ ≤ 0`, the stationary probability density with zero flux at zero is unique on
  `(0,∞)`. It is `exp(W(x))/x²` with `W' = 2 Φ/(σ² x)`. Set `γ = σ²/μ(z)`. At `δ = 0` this
  is the lognormal law with log mean `log xL(z) - γ` and log variance `γ`. For negative `δ` it
  is the Amoroso law with shape `k = 1 + 1/(γ |δ|)` and scale `θ = xL(z) (γ δ²)^(-1/|δ|)`.
  Its density times `x^(k+1)` tends to `|δ| θ^k / Γ(k/|δ|) > 0` at infinity. The densities
  converge pointwise on the positive half-line to the lognormal density as `δ → 0⁻`.
* Use a probability law `ρ` and `M+1` orthonormal polynomials `Ψ` of degree at most `M`.
  Assume integrability of the pair products and of those products weighted by `-x Φ`, and
  spatial differentiability of the coefficients at positive times and volumes. Testing the
  expansion and its flux against `Ψ k` gives integrable functions of the parameters, with
  integrals `f k` and `∑ h, A k h f h + D ∂ₓ f k`. The matrix of weighted pair integrals plus
  `σ² x I` is symmetric, and `D = σ² x²/2` is positive. The projected conservation law and the
  coefficient system are equivalent at every positive time and volume, with the same derivative.
  Only orthonormality and integrability, not the polynomial representation, enter this calculation.

Source: [A. Medaglia et al., *Uncertainty quantification and control of kinetic models of tumour
 growth under clinical uncertainties* (arXiv:2110.05814v2, §2, in particular §2.2 after (13), and
 §5.1, equations (29)–(30)) (not read; unverified)][medaglia2022kinetic]. -/
public theorem fokkerPlanck_equilibria_galerkin {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {μ xL : Ω → ℝ} {σ : ℝ} (hμ : ∀ z, μ z ∈ Ioo 0 1) (hxL : ∀ z, 0 < xL z) (hσ : σ ≠ 0) :
    (∀ z x, 0 < x →
      (∀ δ ∈ Ico (-1 : ℝ) 0, transition (μ z) δ (x / xL z) * x =
        -(μ z / (2 * δ * xL z ^ δ)) * x ^ (δ + 1) + μ z / (2 * δ) * x) ∧
      Tendsto (fun δ => transition (μ z) δ (x / xL z)) (𝓝 0)
        (𝓝 (-(μ z / 2) * log (x / xL z)))) ∧
    (∀ (z : Ω) (δ b₁ b₂ : ℝ) (Φ : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ)
        [∀ ε, IsProbabilityMeasure (ν ε)] (φ f g : ℝ → ℝ) (K : NNReal),
      Differentiable ℝ φ → Differentiable ℝ (deriv φ) → LipschitzWith K (deriv (deriv φ)) →
      (∀ x, |deriv φ x| ≤ b₁) → (∀ x, |deriv (deriv φ) x| ≤ b₂) →
      (∀ ε, 0 < ε → Integrable (fun η => |η| ^ 3) (ν ε)) →
      (∀ ε, 0 < ε → ∫ η, η ∂ν ε = 0) → (∀ ε, 0 < ε → ∫ η, η ^ 2 ∂ν ε = ε * σ ^ 2) →
      Tendsto (fun ε => (∫ η, |η| ^ 3 ∂ν ε) / ε) (𝓝[>] 0) (𝓝 0) →
      (∀ x, 0 < x → Tendsto (fun ε => Φ ε (x / xL z) / ε) (𝓝[>] 0)
        (𝓝 (transition (μ z) δ (x / xL z)))) →
      (∀ ε, 0 < ε → Measurable (Φ ε)) →
      (∀ ε, 0 < ε → ∀ x, 0 < x → |Φ ε (x / xL z)| ≤ ε * g x) →
      Measurable f → (∀ x, 0 < x → 0 ≤ f x) →
      IntegrableOn (fun x => (x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3) *
        f x) (Ioi 0) →
      Tendsto (fun ε => ∫ x in Ioi 0, collisionIncrement (Φ ε) (ν ε) (xL z) φ x / ε * f x)
        (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, fokkerPlanckGenerator (μ z) σ (xL z) δ φ x * f x))) ∧
    (∀ (z : Ω) (δ : ℝ), δ ∈ Icc (-1) 0 →
      let e := if δ = 0 then lognormalEquilibrium (μ z) σ (xL z)
        else amorosoEquilibrium (μ z) σ (xL z) δ
      IsNoFluxEquilibrium (μ z) σ (xL z) δ e ∧
      (∀ f, IsNoFluxEquilibrium (μ z) σ (xL z) δ f → EqOn f e (Ioi 0)) ∧
      ∃ W : ℝ → ℝ, ∀ x, 0 < x → HasDerivAt W
        (2 * transition (μ z) δ (x / xL z) / (σ ^ 2 * x)) x ∧ e x = exp (W x) / x ^ 2) ∧
    (∀ z, ∀ δ ∈ Ico (-1 : ℝ) 0,
      let k := amorosoShape (μ z) σ δ
      let θ := amorosoScale (μ z) σ (xL z) δ
      0 < |δ| / Gamma (k / |δ|) * θ ^ k ∧
      Tendsto (fun x => x ^ (k + 1) * amorosoEquilibrium (μ z) σ (xL z) δ x) atTop
        (𝓝 (|δ| / Gamma (k / |δ|) * θ ^ k))) ∧
    (∀ z x, 0 < x → Tendsto (fun δ => amorosoEquilibrium (μ z) σ (xL z) δ x) (𝓝[<] 0)
      (𝓝 (lognormalEquilibrium (μ z) σ (xL z) x))) ∧
    ∀ (M : ℕ) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (δ : Ω → ℝ)
      (Ψ : Fin (M + 1) → Ω → ℝ) (f : Fin (M + 1) → ℝ → ℝ → ℝ),
      (∀ k, ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ M ∧ ∀ z : Ω, Ψ k z = p.eval z.val) →
      (∀ k h, Integrable (fun z => Ψ k z * Ψ h z) ρ) →
      (∀ k h, ∫ z, Ψ k z * Ψ h z ∂ρ = if k = h then 1 else 0) →
      (∀ k h x, 0 < x → Integrable (fun z =>
        (-x * transition (μ z) (δ z) (x / xL z)) * (Ψ k z * Ψ h z)) ρ) →
      (∀ h τ x, 0 < τ → 0 < x → DifferentiableAt ℝ (f h τ) x) →
      let A := fun k h x => (∫ z, (-x * transition (μ z) (δ z) (x / xL z)) *
        (Ψ k z * Ψ h z) ∂ρ) + σ ^ 2 * x * (if k = h then 1 else 0)
      let D := fun x : ℝ => σ ^ 2 * x ^ 2 / 2
      let u := fun z τ x => ∑ h, f h τ x * Ψ h z
      let J := fun z τ => flux (μ z) σ (xL z) (δ z) (u z τ)
      let B := fun k τ x => (∑ h, A k h x * f h τ x) + D x * deriv (f k τ) x
      (∀ k h x, A k h x = A h k x) ∧ (∀ x, 0 < x → 0 < D x) ∧
      ∀ k τ x, 0 < τ → 0 < x →
        Integrable (fun z => Ψ k z * u z τ x) ρ ∧ Integrable (fun z => Ψ k z * J z τ x) ρ ∧
        (∫ z, Ψ k z * u z τ x ∂ρ) = f k τ x ∧ (∫ z, Ψ k z * J z τ x ∂ρ) = B k τ x ∧
        ∀ r, (HasDerivAt (fun t => ∫ z, Ψ k z * u z t x ∂ρ) r τ ∧
          HasDerivAt (fun y => ∫ z, Ψ k z * J z τ y ∂ρ) r x) ↔
          (HasDerivAt (fun t => f k t x) r τ ∧ HasDerivAt (B k τ) r x) := by
  refine ⟨?_, fun z => (fokkerPlanck_equilibria (hμ z).1 hσ (hxL z)).1, ?_, ?_,
    fun z => (fokkerPlanck_equilibria (hμ z).1 hσ (hxL z)).2.2.2.1, ?_⟩
  · intro z x hx
    refine ⟨fun δ hδ => ?_, tendsto_transition_zero _ (div_pos hx (hxL z))⟩
    rw [transition_mul_eq hδ.2.ne (hxL z) hx]
    ring
  · intro z δ hδ
    have H := fokkerPlanck_equilibria (hμ z).1 hσ (hxL z)
    by_cases hd : δ = 0
    · subst δ
      simp only [ite_true]
      refine ⟨H.2.1.1, H.2.1.2.1, equilibriumPrimitive hσ H.2.1.1 ?_
        (fun _ => flux_lognormalEquilibrium (hμ z).1 hσ (hxL z))⟩
      intro x hx
      have := (hμ z).1
      simp only [lognormalEquilibrium, hx, ite_true]
      positivity
    · have hn := lt_of_le_of_ne hδ.2 hd
      have he := H.2.2.1 δ hn
      simp only [hd, ite_false]
      refine ⟨he.1, he.2.1, equilibriumPrimitive hσ he.1 ?_
        (fun _ => flux_amorosoEquilibrium (hμ z).1 hσ (hxL z) hn)⟩
      intro x hx
      have := (hμ z).1
      have := hxL z
      have := abs_pos.mpr hd
      simp only [amorosoEquilibrium, hx, ite_true, amorosoScale, amorosoShape]
      positivity
  · intro z δ hδ
    refine ⟨?_, tendsto_rpow_mul_amorosoEquilibrium_atTop hδ.2⟩
    have := (hμ z).1
    have := hxL z
    have hd := hδ.2.ne
    have := abs_pos.mpr hd
    dsimp [amorosoScale, amorosoShape]
    positivity
  · intro m ρ _ δ ψ f _hpoly hi ho hw hf A D u J B
    refine ⟨?_, fun x hx => by dsimp [D]; positivity, ?_⟩
    · intro k h x
      simp only [A, mul_comm (ψ k _) (ψ h _), eq_comm (a := k) (b := h)]
    intro k τ x hτ hx
    have density (t : ℝ) : Integrable (fun z => ψ k z * u z t x) ρ ∧
        (∫ z, ψ k z * u z t x ∂ρ) = f k t x := by
      simpa [u] using projectCombination k (fun _ => 0) (fun _ => 0) (fun h => f h t x)
        (hi k) (ho k) (fun _ => by simp)
    have current (y : ℝ) (hy : 0 < y) : Integrable (fun z => ψ k z * J z τ y) ρ ∧
        (∫ z, ψ k z * J z τ y ∂ρ) = B k τ y :=
      projectFlux k μ xL δ σ y (fun h => f h τ) (fun h => hf h τ y hτ hy) (hi k) (ho k)
        (fun h => hw k h y hy)
    refine ⟨(density τ).1, (current x hx).1, (density τ).2, (current x hx).2, fun r => ?_⟩
    have hj : (fun y => ∫ z, ψ k z * J z τ y ∂ρ) =ᶠ[𝓝 x] B k τ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using (current y hy).2
    simp_rw [(density _).2]
    exact and_congr_right fun _ => hj.hasDerivAt_iff

end Domains.Biology.CancerGenomics.KineticTumourGalerkin

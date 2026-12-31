/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# One-sided unsustainability tests

A representative-agent economy with consumption vectors in `ℝ^m`, productive stocks in `ℝ^n`,
utility `U`, production sets `S(k)` and a discount rate `ρ`, following J. C. V. Pezzey, *One-sided
sustainability tests with amenities, and changes in technology, trade and population*, J. Environ.
Econ. Manag. 48 (2004), 613–631, §2 (not read; unverified). The main theorem states conditions,
listed in its docstring, under which nonpositive real net investment at a time `t`, or nonpositive
growth of green net national product at `t`, implies that utility at `t` exceeds the maximum
sustainable utility at `t`.

## Main definitions

* `EconomicPath`: consumption, net investment and productive stocks, as functions of time.
* `SmoothProduction`: for every stock `k` and every point `z` of the frontier of `S(k)`, on some
  open neighbourhood `V` of `z` the set `S(k)` coincides with the sublevel set `{f ≤ 0}` of a
  function `f` that is `C¹` on `V`, vanishes at `z` and has nonzero differential at `z`.
* `Feasible`: a path that starts at stock `k` at time `a`, has stock derivative `I(s)` within
  `[a, ∞)` and `(c(s), I(s)) ∈ S(K(s))` for every `s ≥ a`, continuous consumption on `[a, ∞)`
  and absolutely integrable discounted utility on `[a, ∞)`.
* `welfare`: the integral `∫_{[a, ∞)} U(c(s)) e^(-ρ(s - a)) ds` of the discounted utility of a
  path, with value `0` in Lean when the integrand is not integrable.
* `sustainableFloors`: the floors `u` such that some feasible path from stock `k` at time `a`
  has `u ≤ U(c(s))` for every `s ≥ a`.
* `hamiltonian`, `netInvestment`, `greenNNP`: `U(c(s)) + Ψ(s) · I(s)`, `Q(s) · I(s)` and
  `P(s) · c(s) + Q(s) · I(s)`.

## Main results

* `utility_gt_maximum_sustainable_of_nonpositive`: under the hypotheses listed in its docstring,
  nonpositive real net investment or nonpositive green NNP growth at `t` implies current utility
  above the maximum sustainable utility at `t`.

## Implementation notes

The proof first shows `H(t) = ρ · welfare(t)`: by the Hamiltonian relation `H' = ρ Ψ · I`, the
derivative of `H(s) e^(-ρ(s - t))` is `-ρ U(c(s)) e^(-ρ(s - t))` for `s > t`; transversality,
the integrability of discounted utility (feasibility at `t`) and the improper fundamental theorem
of calculus on `[t, ∞)` give the identity. The attained maximum sustainable utility `Um` comes
with a feasible continuation `y` from `x`'s stock at `t` whose utility is at least `Um` on
`[t, ∞)`, so `Um / ρ ≤ welfare(y) ≤ welfare(x)` by optimality at `t` and `ρ > 0`. Equality
`Um = ρ · welfare(x)` would give `welfare(y) = welfare(x)`, so by uniqueness `U(c_x(s)) ≥ Um`
for every `s ≥ t`, and
the integral of the nonnegative function `(U(c_x(s)) - Um) e^(-ρ(s - t))`, continuous on
`[t, ∞)`, would vanish; so `U(c_x) = Um` on `[t, ∞)`, against nonconstancy. Hence
`Um < H(t)`. The test `Ẏ(t) ≤ 0` gives `Q(t) · I(t) ≤ 0` by `Ẏ(t) = R(t) Q(t) · I(t)` and
`R(t) > 0`; with `Q(t) = Ψ(t) / (λ(t) π(t))` and `λ(t) π(t) > 0`, `Q(t) · I(t) ≤ 0` gives
`Ψ(t) · I(t) ≤ 0`, so `H(t) ≤ U(c(t))`.

The theorem keeps the full statement of the target it retires, binder names included. Its proof
uses feasibility and optimality of the path only at time `t`, the Hamiltonian relation only for
`s ≥ t`, and the positivity of `λ` and `π`, the investment-price formula and the identity
`Ẏ = R Q · I` only at `t`; from the `C²` hypothesis on `U` it uses only continuity. It does not
use ten hypotheses: concavity and monotonicity of `U`, convexity and smoothness of production,
`K(0) = K₀`, the consumption-price formula, the price derivatives, the Divisia condition, the
formula for the real interest rate, and the hypothesis that `Ẏ` is the derivative of green NNP.
They belong to the setting of the target statement and are kept; for this reason the theorem is
marked `nolint unusedArguments` and the unused-variables linter is off for it.
-/

@[expose] public section

namespace MathlibExt.Economics.OneSidedUnsustainability

open Set Filter MeasureTheory
open scoped Topology

/-- Consumption (including amenities), net investment, and productive stocks. -/
structure EconomicPath (m n : ℕ) where
  consumption : ℝ → Fin m → ℝ
  investment : ℝ → Fin n → ℝ
  stocks : ℝ → Fin n → ℝ

/-- A smooth production boundary has local regular `C¹` sublevel descriptions. -/
def SmoothProduction {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ k z, z ∈ frontier (S k) →
    ∃ (f : ((Fin m → ℝ) × (Fin n → ℝ)) → ℝ)
      (V : Set ((Fin m → ℝ) × (Fin n → ℝ))),
      IsOpen V ∧ z ∈ V ∧ ContDiffOn ℝ 1 f V ∧ f z = 0 ∧
        fderiv ℝ f z ≠ 0 ∧ ∀ w ∈ V, (w ∈ S k ↔ f w ≤ 0)

/-- A feasible admissible path starts at `k`, obeys stock evolution and production,
    has continuous consumption, and has absolutely integrable discounted utility.
    Derivatives at the starting time are right derivatives. -/
def Feasible {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ)
    (x : EconomicPath m n) : Prop :=
  x.stocks a = k ∧ ContinuousOn x.consumption (Ici a) ∧
    IntegrableOn (fun s => U (x.consumption s) * Real.exp (-ρ * (s - a))) (Ici a) ∧
    ∀ s ∈ Ici a,
      HasDerivWithinAt x.stocks (x.investment s) (Ici a) s ∧
        (x.consumption s, x.investment s) ∈ S (x.stocks s)

/-- Discounted utility of a continuation, using Lebesgue measure on `[a, ∞)`. -/
noncomputable def welfare {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (ρ a : ℝ) (x : EconomicPath m n) : ℝ :=
  ∫ s in Ici a, U (x.consumption s) * Real.exp (-ρ * (s - a))

/-- Utility floors attained along feasible continuations from the given stock. -/
def sustainableFloors {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ) : Set ℝ :=
  {u | ∃ x : EconomicPath m n, Feasible S U ρ a k x ∧
    ∀ s ∈ Ici a, u ≤ U (x.consumption s)}

/-- The current-value Hamiltonian of a path at time `s`, given investment prices `Ψ`:
    the utility of consumption plus net investment valued at `Ψ(s)`, that is
    `U(c(s)) + Ψ(s) · I(s)`, where `c` is the path's consumption and `I` its net investment. -/
def hamiltonian {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (x : EconomicPath m n) (Ψ : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  U (x.consumption s) + Ψ s ⬝ᵥ x.investment s

/-- Real net investment of a path at time `s`: its net investment `I(s)` valued at the
    real investment prices `Q(s)`, that is `Q(s) · I(s)`. -/
def netInvestment {m n : ℕ} (x : EconomicPath m n)
    (Q : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  Q s ⬝ᵥ x.investment s

/-- Green net national product of a path at time `s`: its consumption `c(s)` valued at
    the real consumption prices `P(s)` plus its real net investment, that is
    `P(s) · c(s) + Q(s) · I(s)`. -/
def greenNNP {m n : ℕ} (x : EconomicPath m n)
    (P : ℝ → Fin m → ℝ) (Q : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  P s ⬝ᵥ x.consumption s + netInvestment x Q s

set_option linter.unusedVariables false in
/-- **Nonpositive real net investment or nonpositive green NNP growth implies current
    utility above the maximum sustainable utility.** Consumption vectors lie in `ℝ^m`
    and stock vectors in `ℝ^n`; utility `U` is concave, nondecreasing and twice
    continuously differentiable; each production set `S(k)` is convex with a smooth
    boundary; the discount rate is `ρ > 0`. The path `x` starts at stock `K₀`, is
    feasible from its own stock at every time `a ≥ 0`, and maximizes discounted
    continuation utility among feasible paths from that stock at every `a ≥ 0`.
    Fix `t ≥ 0`. Assume jointly that the utility continuation on `[t, ∞)` is unique
    (every feasible continuation from `x`'s stock at `t` with the same welfare has the
    same utility at every `s ≥ t`) and not constant on `[t, ∞)`. Along the path, for
    `s ≥ 0`, the current-value Hamiltonian `H(s) = U(c(s)) + Ψ(s) · I(s)` satisfies
    `H'(s) = ρ Ψ(s) · I(s)`; real prices are `P(s) = ∇U(c(s)) / (λ(s) π(s))` and
    `Q(s) = Ψ(s) / (λ(s) π(s))` with `λ(s) > 0` and `π(s) > 0`; the Divisia condition
    `P'(s) · c(s) = 0` holds; the real interest rate is
    `R(s) = ρ - λ'(s)/λ(s) - π'(s)/π(s)`; and green NNP
    `Y(s) = P(s) · c(s) + Q(s) · I(s)` satisfies `Y'(s) = R(s) Q(s) · I(s)`. Assume
    further that `R(t) > 0`, that `H(s) e^(-ρ(s - t)) → 0` as `s → ∞`, and that the
    maximum sustainable utility `Um` at `t` (the largest floor at or above which some
    feasible continuation from `x`'s stock at `t` keeps utility at every `s ≥ t`) is
    attained. Then real net investment `Q(t) · I(t) ≤ 0`, or green NNP growth
    `Y'(t) ≤ 0`, implies `Um < U(c(t))`. Both tests include equality; no converse is
    asserted.

    Admissible paths have continuous consumption and absolutely integrable discounted
    utility. Time derivatives are within `[0, ∞)` (right derivatives at zero). Smooth
    production means a locally regular `C¹` boundary. Marginal utilities are
    coordinates of the Fréchet differential in the standard basis.

    Source: J. C. V. Pezzey, "One-sided sustainability tests with amenities, and
    changes in technology, trade and population", Journal of Environmental
    Economics and Management 48(1):613–631 (2004), Sections 2.1–2.2, Proposition 1,
    https://doi.org/10.1016/j.jeem.2003.10.002.

    Source: G. B. Asheim and M. L. Weitzman, "Does NNP growth indicate welfare
    improvement?", Economics Letters 73:233–239 (2001). -/
@[nolint unusedArguments]
theorem utility_gt_maximum_sustainable_of_nonpositive
    {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ : ℝ) (K₀ : Fin n → ℝ)
    (x : EconomicPath m n) (Ψ Q : ℝ → Fin n → ℝ)
    (P Pdot : ℝ → Fin m → ℝ) (lam π lamdot πdot R Ydot : ℝ → ℝ)
    (t Um : ℝ)
    (h_time : 0 ≤ t) (h_discount : 0 < ρ)
    (h_utility_concave : ConcaveOn ℝ univ U)
    (h_utility_monotone : Monotone U)
    (h_utility_smooth : ContDiff ℝ 2 U)
    (h_production_convex : ∀ k, Convex ℝ (S k))
    (h_production_smooth : SmoothProduction S)
    (h_initial : x.stocks 0 = K₀)
    (h_feasible : ∀ a, 0 ≤ a → Feasible S U ρ a (x.stocks a) x)
    (h_optimal : ∀ a, 0 ≤ a → ∀ y : EconomicPath m n,
      Feasible S U ρ a (x.stocks a) y → welfare U ρ a y ≤ welfare U ρ a x)
    (h_unique_nonconstant :
      (∀ y : EconomicPath m n, Feasible S U ρ t (x.stocks t) y →
        welfare U ρ t y = welfare U ρ t x →
          ∀ s ∈ Ici t, U (y.consumption s) = U (x.consumption s)) ∧
      ∃ s₁ ∈ Ici t, ∃ s₂ ∈ Ici t, U (x.consumption s₁) ≠ U (x.consumption s₂))
    (h_hamiltonian : ∀ s ∈ Ici 0,
      HasDerivWithinAt (hamiltonian U x Ψ)
        (ρ * (Ψ s ⬝ᵥ x.investment s)) (Ici 0) s)
    (h_positive_prices : ∀ s ∈ Ici 0, 0 < lam s ∧ 0 < π s)
    (h_consumption_prices : ∀ s ∈ Ici 0, ∀ j : Fin m,
      P s j = fderiv ℝ U (x.consumption s) (Pi.single j 1) / (lam s * π s))
    (h_investment_prices : ∀ s ∈ Ici 0, ∀ j : Fin n,
      Q s j = Ψ s j / (lam s * π s))
    (h_price_derivatives : ∀ s ∈ Ici 0,
      HasDerivWithinAt lam (lamdot s) (Ici 0) s ∧
      HasDerivWithinAt π (πdot s) (Ici 0) s ∧
      HasDerivWithinAt P (Pdot s) (Ici 0) s)
    (h_divisia : ∀ s ∈ Ici 0, Pdot s ⬝ᵥ x.consumption s = 0)
    (h_interest : ∀ s ∈ Ici 0, R s = ρ - lamdot s / lam s - πdot s / π s)
    (h_green_derivative : ∀ s ∈ Ici 0,
      HasDerivWithinAt (greenNNP x P Q) (Ydot s) (Ici 0) s)
    (h_green_identity : ∀ s ∈ Ici 0, Ydot s = R s * netInvestment x Q s)
    (h_maximum : IsGreatest (sustainableFloors S U ρ t (x.stocks t)) Um)
    (h_positive_interest : 0 < R t)
    (h_transversality : Tendsto
      (fun s => hamiltonian U x Ψ s * Real.exp (-ρ * (s - t))) atTop (𝓝 0))
    (h_test : netInvestment x Q t ≤ 0 ∨ Ydot t ≤ 0) :
    Um < U (x.consumption t) := by
  obtain ⟨h_unique, s₁, hs₁, s₂, hs₂, h_ne⟩ := h_unique_nonconstant
  have hρ0 : ρ ≠ 0 := h_discount.ne'
  -- The discount factor `e(s) = exp(-ρ (s - t))` and its integral `1 / ρ` over `[t, ∞)`.
  set e : ℝ → ℝ := fun s => Real.exp (-ρ * (s - t)) with he_def
  have he_pos : ∀ s, 0 < e s := fun s => Real.exp_pos _
  have he_deriv : ∀ s, HasDerivAt e (-ρ * e s) s := by
    intro s
    have h : HasDerivAt (fun s => Real.exp (-ρ * (s - t)))
        (Real.exp (-ρ * (s - t)) * (-ρ * 1)) s :=
      (((hasDerivAt_id' s).sub_const t).const_mul (-ρ)).exp
    exact h.congr_deriv (by simp only [he_def]; ring)
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_atTop_add_const_right _ (-t) tendsto_id).const_mul_atTop_of_neg
      (neg_neg_iff_pos.2 h_discount)
  have he_int : IntegrableOn e (Ioi t) := by
    refine IntegrableOn.congr_fun
      ((exp_neg_integrableOn_Ioi t h_discount).mul_const (Real.exp (ρ * t)))
      (fun s _ => ?_) measurableSet_Ioi
    simp only [he_def, ← Real.exp_add]
    ring_nf
  have he_integral : ρ * ∫ s in Ici t, e s = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => he_deriv s)
      (he_int.const_mul (-ρ)) he_tendsto
    rw [integral_const_mul] at h
    rw [integral_Ici_eq_integral_Ioi]
    have he_t : e t = 1 := by simp [he_def]
    linarith
  -- Step 1: `H(t) = ρ · welfare(t)`, by the improper fundamental theorem of calculus applied to
  -- `H(s) e(s)`, whose derivative on `(t, ∞)` is `-ρ U(c(s)) e(s)`.
  obtain ⟨-, h_cont, h_int, -⟩ := h_feasible t h_time
  have hW : hamiltonian U x Ψ t = ρ * welfare U ρ t x := by
    have hderiv : ∀ s ∈ Ioi t, HasDerivAt (fun s => hamiltonian U x Ψ s * e s)
        (-ρ * (U (x.consumption s) * e s)) s := by
      intro s hs
      have hs0 : 0 < s := lt_of_le_of_lt h_time hs
      have hH := (h_hamiltonian s hs0.le).hasDerivAt (Ici_mem_nhds hs0)
      convert hH.mul (he_deriv s) using 1
      simp only [hamiltonian]
      ring
    have hcont : ContinuousWithinAt (fun s => hamiltonian U x Ψ s * e s) (Ici t) t :=
      (((h_hamiltonian t h_time).continuousWithinAt).mono (Ici_subset_Ici.2 h_time)).mul
        (he_deriv t).continuousAt.continuousWithinAt
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      ((h_int.mono_set Ioi_subset_Ici_self).const_mul (-ρ)) h_transversality
    rw [integral_const_mul] at h
    have he_t : e t = 1 := by simp [he_def]
    rw [welfare, integral_Ici_eq_integral_Ioi]
    rw [he_t] at h
    linarith
  -- Step 2: `Um < H(t)`. The attained floor has a feasible continuation `y` with
  -- `Um ≤ U(c_y)` on `[t, ∞)`, so `Um / ρ ≤ welfare y ≤ welfare x`; equality would force
  -- `U(c_x) = Um` on `[t, ∞)` by uniqueness and continuity, against nonconstancy.
  obtain ⟨y, hyF, hy_floor⟩ := h_maximum.1
  have hy_int := hyF.2.2.1
  have hUm_int : IntegrableOn (fun s => Um * e s) (Ici t) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (f := e) (by simp)).2 he_int).const_mul Um
  have hy_ge : Um * ∫ s in Ici t, e s ≤ welfare U ρ t y := by
    rw [← integral_const_mul, welfare]
    exact setIntegral_mono_on hUm_int hy_int measurableSet_Ici fun s hs =>
      mul_le_mul_of_nonneg_right (hy_floor s hs) (he_pos s).le
  have hy_le := h_optimal t h_time y hyF
  have hUm_eq : Um * ∫ s in Ici t, e s = Um / ρ := by
    rw [eq_div_iff hρ0]
    calc Um * (∫ s in Ici t, e s) * ρ = Um * (ρ * ∫ s in Ici t, e s) := by ring
      _ = Um := by rw [he_integral, mul_one]
  have hUm_lt : Um < hamiltonian U x Ψ t := by
    rw [hW]
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · have : Um / ρ ≤ welfare U ρ t x := by linarith
      rwa [div_le_iff₀' h_discount] at this
    · have hWx : welfare U ρ t x = Um / ρ := by
        rw [heq]; field_simp
      have hwy : welfare U ρ t y = welfare U ρ t x := by linarith
      have hx_floor : ∀ s ∈ Ici t, Um ≤ U (x.consumption s) := fun s hs =>
        (h_unique y hyF hwy s hs) ▸ hy_floor s hs
      set g : ℝ → ℝ := fun s => (U (x.consumption s) - Um) * e s with hg_def
      have hg_int : IntegrableOn g (Ici t) := by
        refine IntegrableOn.congr_fun (h_int.sub hUm_int) (fun s _ => ?_) measurableSet_Ici
        simp only [Pi.sub_apply, hg_def, he_def]
        ring
      have hg_zero : ∫ s in Ici t, g s = 0 := by
        have hsub := integral_sub h_int hUm_int
        have hg_eq : ∫ s in Ici t, g s = ∫ s in Ici t,
            (U (x.consumption s) * Real.exp (-ρ * (s - t)) - Um * e s) := by
          congr 1
          funext s
          simp only [hg_def, he_def]
          ring
        rw [hg_eq, hsub, integral_const_mul, hUm_eq]
        rw [welfare] at hWx
        linarith
      have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ici t)] g :=
        ae_restrict_of_forall_mem measurableSet_Ici fun s hs =>
          mul_nonneg (sub_nonneg.2 (hx_floor s hs)) (he_pos s).le
      have hg_ae := (setIntegral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).1 hg_zero
      have hg_cont : ContinuousOn g (Ici t) :=
        ((h_utility_smooth.continuous.comp_continuousOn h_cont).sub continuousOn_const).mul
          (Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul _)
            |>.continuousOn)
      have hg_eq := Measure.eqOn_of_ae_eq hg_ae hg_cont continuousOn_const
        (by rw [interior_Ici, closure_Ioi])
      have hU_const : ∀ s ∈ Ici t, U (x.consumption s) = Um := by
        intro s hs
        have h0 : (U (x.consumption s) - Um) * e s = 0 := hg_eq hs
        rcases mul_eq_zero.1 h0 with h | h
        · linarith
        · exact absurd h (he_pos s).ne'
      exact h_ne ((hU_const s₁ hs₁).trans (hU_const s₂ hs₂).symm)
  -- Step 3: either test gives `Q(t) · I(t) ≤ 0`, hence `Ψ(t) · I(t) ≤ 0` and `H(t) ≤ U(c(t))`.
  have hNI : netInvestment x Q t ≤ 0 := by
    rcases h_test with h | h
    · exact h
    · have hY := h_green_identity t h_time
      by_contra hpos
      have := mul_pos h_positive_interest (not_le.1 hpos)
      linarith
  obtain ⟨hlam, hπ⟩ := h_positive_prices t h_time
  have hΨ : Ψ t = (lam t * π t) • Q t := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, h_investment_prices t h_time j]
    field_simp
  have hΨI : Ψ t ⬝ᵥ x.investment t ≤ 0 := by
    rw [hΨ, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hlam hπ).le hNI
  have hH_le : hamiltonian U x Ψ t ≤ U (x.consumption t) := by
    simp only [hamiltonian]
    linarith
  exact lt_of_lt_of_le hUm_lt hH_le

end MathlibExt.Economics.OneSidedUnsustainability

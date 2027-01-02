/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import MathlibExt.MeasureTheory.Function.ConditionalExpectation.BestPredictor

/-!
# Classical true-score theory with coefficient alpha and coefficient omega

D02.0: for a square-integrable score `X` and a sub-σ-algebra `m`, the true
score is the conditional expectation `μ[X | m]` and the error is
`X - μ[X | m]`. The error has conditional mean zero, hence mean zero; true
score and error are uncorrelated; the total spread splits into true-score
plus error spread. The spread here is Mathlib `variance`, defined as
`(evariance X μ).toReal`, so the L² hypothesis `MemLp X 2 μ` is the
operative integrability condition.

D02.4: Cronbach coefficient alpha (Cronbach 1951, as cited in Martinková
and Hladká, Eq. 4.13). `coefficientAlpha` is only the raw totalized algebraic
expression `k / (k - 1) * (1 - ∑ item spreads / total spread)`, set to `0`
unless `2 ≤ k` and the total spread is positive. That guard is the algebraic
domain of the ratio, not the textbook domain: the definition accepts any
measure and any items, Mathlib `variance` turns an infinite variance into `0`,
and under a measure that is not a probability measure it is not the population
variance. The textbook population alpha needs `IsProbabilityMeasure μ` and
square-integrable items; every theorem here about `coefficientAlpha` assumes
both (item square-integrability follows from the model hypotheses). Under
tau-equivalence with uncorrelated errors, alpha equals the composite
reliability ratio (see `coefficientAlpha_eq_variance_div_of_tauEquivalent`),
with the equal-error case in
`coefficientAlpha_eq_of_tauEquivalent_of_variance_eq`. Without the
zero-covariance model hypotheses this module proves no relation between alpha
and reliability.

D06.4: McDonald coefficient omega for a one-factor congeneric sum, with the
displayed `ω₁` formula taken from the semTools `reliability` documentation
(which cites Bollen 1980 and Raykov 2001). Under the full one-factor model
hypotheses with positive total spread, omega lies in `[0, 1]` (see
`coefficientOmega_mem_Icc`); the diagonal form (see
`coefficientOmega_eq_of_diagonal`) is pure algebra with no model. The error
covariance matrix `Θ` is meant to be symmetric; the double sum then equals
the displayed `∑ θᵢᵢ + 2 ∑_{i<j} θᵢⱼ` form. The factor scale is not
identified: rescaling loadings and factor spread leaves omega unchanged
(see `omega_invariant_under_rescaling`).

## References

- Martinková and Hladká, Chapter 4 (coefficient alpha, Eq. 4.8 and
  Eq. 4.13; alpha can be lower or greater than the reliability under
  correlated errors).
- Cronbach (1951), as cited in Martinková and Hladká, Eq. 4.13.
- semTools `reliability` documentation, source of the displayed `ω₁`
  formula, citing Bollen (1980) and Raykov (2001).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Measurement

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- For a probability measure `μ`, a sub-σ-algebra `m` (`hm`) and an integrable `X` (`hX`), the
error `X - μ[X | m]` has conditional mean zero given `m`. -/
theorem condExp_sub_condExp_ae_eq_zero {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) : μ[X - μ[X | m] | m] =ᵐ[μ] 0 := by
  refine (condExp_sub hX integrable_condExp m).trans ?_
  rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]

/-- Mean-zero error: for a probability measure `μ`, a sub-σ-algebra `m` (`hm`) and an integrable
`X` (`hX`), the error `X - μ[X | m]` integrates to zero. -/
theorem integral_sub_condExp_eq_zero {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) : ∫ ω, (X - μ[X | m]) ω ∂μ = 0 := by
  rw [integral_sub' hX integrable_condExp, integral_condExp hm, sub_self]

/-- Zero covariance between true score and error: for a probability measure `μ`, a sub-σ-algebra
`m` (`hm`) and a square-integrable `X` (`hX`), `μ[X | m]` and `X - μ[X | m]` are uncorrelated. -/
theorem covariance_condExp_sub_condExp_eq_zero {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) : cov[μ[X | m], X - μ[X | m]; μ] = 0 := by
  have key := MeasureTheory.integral_sub_condExp_mul_eq_zero hm hX
    ((hX.condExp one_le_two).sub (memLp_const (∫ a, μ[X | m] a ∂μ)))
    (stronglyMeasurable_condExp.sub stronglyMeasurable_const)
  rw [covariance, integral_sub_condExp_eq_zero m hm (hX.integrable one_le_two)]
  simpa only [sub_zero, Pi.sub_apply, mul_comm] using key

/-- Total spread splits into true-score plus error spread. -/
theorem variance_eq_variance_condExp_add_variance_sub_condExp {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    Var[X; μ] = Var[μ[X | m]; μ] + Var[X - μ[X | m]; μ] := by
  have hT : MemLp μ[X | m] 2 μ := hX.condExp one_le_two
  have h := variance_add hT (hX.sub hT)
  rwa [add_sub_cancel, covariance_condExp_sub_condExp_eq_zero m hm hX, mul_zero, add_zero] at h

/-- One-factor plumbing: each item is square-integrable. -/
private theorem memLp_X_of_oneFactor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {ν : Fin k → ℝ} {lam : Fin k → ℝ} {F : Ω → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => ν i + lam i * F ω + E i ω)
    (hF : MemLp F 2 μ) (hE : ∀ i, MemLp (E i) 2 μ) (i : Fin k) :
    MemLp (X i) 2 μ :=
  hX i ▸ ((memLp_const _).add (hF.const_mul (lam i))).add (hE i)

/-- One-factor plumbing: item covariance splits into common plus error part. -/
private theorem cov_X_of_oneFactor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {ν : Fin k → ℝ} {lam : Fin k → ℝ} {F : Ω → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => ν i + lam i * F ω + E i ω)
    (hF : MemLp F 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hFE : ∀ i, cov[F, E i; μ] = 0)
    (i j : Fin k) :
    cov[X i, X j; μ] = lam i * lam j * Var[F; μ] + cov[E i, E j; μ] := by
  have hS i := hF.const_mul (lam i)
  have e i : X i = fun ω => ν i + ((fun ω => lam i * F ω) + E i) ω := by
    rw [hX i]
    exact funext fun ω => add_assoc _ _ _
  have hi i := ((hS i).add (hE i)).integrable one_le_two
  rw [e i, e j, covariance_const_add_left (hi i), covariance_const_add_right (hi j),
    covariance_add_left (hS i) (hE i) ((hS j).add (hE j)),
    covariance_add_right (hS i) (hS j) (hE j), covariance_add_right (hE i) (hS j) (hE j)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, covariance_comm (E i) F, hFE,
    covariance_self hF.aemeasurable]
  ring

/-- Spread of the composite under a one-factor congeneric model: for a probability measure `μ`
and items `X i = ν i + lam i * F + E i` (`hX`) with a square-integrable factor `F` (`hF`) and
errors `E i` (`hE`), each error uncorrelated with `F` (`hFE`), the composite spread splits into
`(∑ lam) ^ 2 * Var[F]` plus the summed error (co)spreads. -/
theorem variance_sum_of_oneFactor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {ν : Fin k → ℝ} {lam : Fin k → ℝ} {F : Ω → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => ν i + lam i * F ω + E i ω)
    (hF : MemLp F 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hFE : ∀ i, cov[F, E i; μ] = 0) :
    Var[fun ω => ∑ i, X i ω; μ]
      = (∑ i, lam i) ^ 2 * Var[F; μ] + ∑ i, ∑ j, cov[E i, E j; μ] := by
  rw [variance_fun_sum (memLp_X_of_oneFactor μ hX hF hE)]
  simp_rw [cov_X_of_oneFactor μ hX hF hE hFE, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- A tau-equivalent item `X i = T + c i + E i` is a one-factor item with intercept `c i`,
loading `1` and factor `T`. -/
private theorem eq_oneFactor_of_tauEquivalent {Ω : Type*} {k : ℕ} {X : Fin k → Ω → ℝ}
    {T : Ω → ℝ} {c : Fin k → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => T ω + c i + E i ω) :
    ∀ i, X i = fun ω => c i + 1 * T ω + E i ω := by
  intro i
  rw [hX i]
  funext ω
  ring

/-- The raw totalized algebraic expression of Cronbach's coefficient alpha,
`k / (k - 1) * (1 - ∑ Var[Xᵢ] / Var[∑ Xᵢ])` (Cronbach 1951, as cited in
Martinková and Hladká, Eq. 4.13), set to `0` unless `2 ≤ k` and
`0 < Var[∑ Xᵢ]`.

The guard covers only the algebraic domain of the ratio. The definition accepts
any measure and any items: Mathlib `variance` is `(evariance X μ).toReal`, so an
infinite variance counts as `0`, and without `IsProbabilityMeasure μ` it is not
the population variance. The value is the textbook population alpha only for a
probability measure and square-integrable items, which every theorem below
assumes. Without the zero-covariance model hypotheses, alpha is not identified
with reliability. -/
noncomputable def coefficientAlpha {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {k : ℕ} (X : Fin k → Ω → ℝ) : ℝ :=
  if 2 ≤ k ∧ 0 < Var[fun ω => ∑ i, X i ω; μ] then
    (k : ℝ) / ((k : ℝ) - 1) * (1 - (∑ i, Var[X i; μ]) / Var[fun ω => ∑ i, X i ω; μ])
  else 0

/-- A real double sum `∑ i, ∑ j, f i j` over `i j : Fin k` whose off-diagonal terms
(`i ≠ j`) vanish equals the diagonal sum `∑ i, f i i`. -/
private theorem sum_sum_eq_sum_diag {k : ℕ} (f : Fin k → Fin k → ℝ)
    (h : ∀ i j, i ≠ j → f i j = 0) : ∑ i, ∑ j, f i j = ∑ i, f i i :=
  Finset.sum_congr rfl (fun i _ => Fintype.sum_eq_single i (fun j hji => h i j hji.symm))

/-- Spread of the composite under tau-equivalence: for a probability measure `μ` and items
`X i = T + c i + E i` (`hX`) with a square-integrable true score `T` (`hT`) and errors `E i`
(`hE`), the errors uncorrelated with `T` (`hTE`) and with each other (`hEE`), the composite
spread splits into `k ^ 2 * Var[T]` plus the summed error spreads. -/
theorem variance_sum_of_tauEquivalent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {T : Ω → ℝ} {c : Fin k → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => T ω + c i + E i ω)
    (hT : MemLp T 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hTE : ∀ i, cov[T, E i; μ] = 0)
    (hEE : ∀ i j, i ≠ j → cov[E i, E j; μ] = 0) :
    Var[fun ω => ∑ i, X i ω; μ] = (k : ℝ) ^ 2 * Var[T; μ] + ∑ i, Var[E i; μ] := by
  have hdiag : ∀ i, cov[E i, E i; μ] = Var[E i; μ] :=
    fun i => covariance_self (hE i).aemeasurable
  rw [variance_sum_of_oneFactor μ (eq_oneFactor_of_tauEquivalent hX) hT hE hTE,
    sum_sum_eq_sum_diag (fun i j => cov[E i, E j; μ]) hEE]
  simp [hdiag]

/-- Under tau-equivalence, coefficient alpha equals the composite reliability
ratio `Var[k * T] / Var[∑ Xᵢ]`. -/
theorem coefficientAlpha_eq_variance_div_of_tauEquivalent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {T : Ω → ℝ} {c : Fin k → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => T ω + c i + E i ω)
    (hT : MemLp T 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hTE : ∀ i, cov[T, E i; μ] = 0)
    (hEE : ∀ i j, i ≠ j → cov[E i, E j; μ] = 0)
    (hk : 2 ≤ k) (hpos : 0 < Var[fun ω => ∑ i, X i ω; μ]) :
    coefficientAlpha μ X = Var[fun ω => (k : ℝ) * T ω; μ] / Var[fun ω => ∑ i, X i ω; μ] := by
  have hX' := eq_oneFactor_of_tauEquivalent hX
  have hitem : ∀ i, Var[X i; μ] = Var[T; μ] + Var[E i; μ] := fun i => by
    rw [← covariance_self (memLp_X_of_oneFactor μ hX' hT hE i).aemeasurable,
      cov_X_of_oneFactor μ hX' hT hE hTE i i, covariance_self (hE i).aemeasurable, one_mul,
      one_mul]
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
  have hD := hpos.ne'
  rw [variance_sum_of_tauEquivalent μ hX hT hE hTE hEE] at hD
  unfold coefficientAlpha
  rw [ite_eq_left ⟨hk, hpos⟩, variance_sum_of_tauEquivalent μ hX hT hE hTE hEE, variance_const_mul]
  simp only [hitem, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- Under tau-equivalence `X i = T + c i + E i` (`hX`) for a probability measure `μ`, with a
square-integrable true score `T` (`hT`) and errors `E i` (`hE`), the errors uncorrelated with
`T` (`hTE`) and with each other (`hEE`), at least two items (`hk : 2 ≤ k`), positive total
spread (`hpos`) and equal error spreads `σ2` (`hσ`), coefficient alpha
takes the Eq. 4.8 form `k ^ 2 * Var[T] / (k ^ 2 * Var[T] + k * σ2)`
(Eq. 4.8 of Martinková and Hladká). -/
theorem coefficientAlpha_eq_of_tauEquivalent_of_variance_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {T : Ω → ℝ} {c : Fin k → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => T ω + c i + E i ω)
    (hT : MemLp T 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hTE : ∀ i, cov[T, E i; μ] = 0)
    (hEE : ∀ i j, i ≠ j → cov[E i, E j; μ] = 0)
    (hk : 2 ≤ k) (hpos : 0 < Var[fun ω => ∑ i, X i ω; μ])
    (σ2 : ℝ) (hσ : ∀ i, Var[E i; μ] = σ2) :
    coefficientAlpha μ X
      = (k : ℝ) ^ 2 * Var[T; μ] / ((k : ℝ) ^ 2 * Var[T; μ] + k * σ2) := by
  rw [coefficientAlpha_eq_variance_div_of_tauEquivalent μ hX hT hE hTE hEE hk hpos,
    variance_sum_of_tauEquivalent μ hX hT hE hTE hEE, variance_const_mul]
  simp [hσ]

/-- McDonald's coefficient omega `ω₁ = (Σ λ)² φ / ((Σ λ)² φ + Σ Σ Θ)`
for a one-factor congeneric model (displayed formula from the semTools
`reliability` documentation, which cites Bollen 1980 and Raykov 2001).

`Θ` is meant to be a symmetric error covariance matrix; the double sum then
equals the displayed `∑ θᵢᵢ + 2 ∑_{i<j} θᵢⱼ` form.

The factor scale is not identified: rescaling loadings by `c ≠ 0` and the
factor spread to `φ / c ^ 2` leaves omega unchanged (see
`omega_invariant_under_rescaling`). -/
noncomputable def coefficientOmega {k : ℕ} (lam : Fin k → ℝ) (φ : ℝ)
    (Θ : Fin k → Fin k → ℝ) : ℝ :=
  (∑ i, lam i) ^ 2 * φ / ((∑ i, lam i) ^ 2 * φ + ∑ i, ∑ j, Θ i j)

/-- The factor scale of omega is not identified: rescaling the loadings by a
nonzero `c` and the factor spread to `φ / c ^ 2` leaves omega unchanged. -/
theorem omega_invariant_under_rescaling {k : ℕ} (lam : Fin k → ℝ) (φ : ℝ)
    (Θ : Fin k → Fin k → ℝ) (c : ℝ) (hc : c ≠ 0) :
    coefficientOmega (fun i => c * lam i) (φ / c ^ 2) Θ
      = coefficientOmega lam φ Θ := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnum : (c * ∑ i, lam i) ^ 2 * (φ / c ^ 2)
      = (∑ i, lam i) ^ 2 * φ := by
    field_simp
  unfold coefficientOmega
  simp only [← Finset.mul_sum, hnum]

/-- Totalized algebraic form of the omega spread ratio, without the
positive-denominator domain hypothesis. -/
private theorem coefficientOmega_eq_variance_div_totalized {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {ν : Fin k → ℝ} {lam : Fin k → ℝ} {F : Ω → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => ν i + lam i * F ω + E i ω)
    (hF : MemLp F 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hFE : ∀ i, cov[F, E i; μ] = 0)
    {φ : ℝ} {Θ : Fin k → Fin k → ℝ}
    (hφ : Var[F; μ] = φ) (hΘ : ∀ i j, cov[E i, E j; μ] = Θ i j) :
    coefficientOmega lam φ Θ
      = Var[fun ω => (∑ i, lam i) * F ω; μ]
        / Var[fun ω => ∑ i, X i ω; μ] := by
  simp only [coefficientOmega, variance_sum_of_oneFactor μ hX hF hE hFE, variance_const_mul, hφ, hΘ]

/-- Under a one-factor congeneric model with specified factor spread `φ`
and error (co)spreads `Θ`, coefficient omega equals the composite
reliability ratio `Var[(Σ lam) * F] / Var[∑ Xᵢ]`.

This equality is a reliability only when the denominator is positive
(hypothesis `hpos`). -/
theorem coefficientOmega_eq_variance_div_variance {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {ν : Fin k → ℝ} {lam : Fin k → ℝ} {F : Ω → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => ν i + lam i * F ω + E i ω)
    (hF : MemLp F 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hFE : ∀ i, cov[F, E i; μ] = 0)
    {φ : ℝ} {Θ : Fin k → Fin k → ℝ}
    (hφ : Var[F; μ] = φ) (hΘ : ∀ i j, cov[E i, E j; μ] = Θ i j)
    (hpos : 0 < Var[fun ω => ∑ i, X i ω; μ]) :
    coefficientOmega lam φ Θ
      = Var[fun ω => (∑ i, lam i) * F ω; μ]
        / Var[fun ω => ∑ i, X i ω; μ] := by
  have _hne : Var[fun ω => ∑ i, X i ω; μ] ≠ 0 := ne_of_gt hpos
  exact coefficientOmega_eq_variance_div_totalized μ hX hF hE hFE hφ hΘ

/-- Under uncorrelated errors, coefficient omega takes the diagonal form
`(Σ lam) ^ 2 * φ / ((Σ lam) ^ 2 * φ + ∑ Θᵢᵢ)`. This is pure algebra with no
model: the `[0, 1]` range claim belongs to the full one-factor model (see
`coefficientOmega_mem_Icc`), not to this form. -/
theorem coefficientOmega_eq_of_diagonal {k : ℕ} (lam : Fin k → ℝ) (φ : ℝ)
    (Θ : Fin k → Fin k → ℝ) (hΘ : ∀ i j, i ≠ j → Θ i j = 0) :
    coefficientOmega lam φ Θ
      = (∑ i, lam i) ^ 2 * φ / ((∑ i, lam i) ^ 2 * φ + ∑ i, Θ i i) := by
  unfold coefficientOmega
  rw [sum_sum_eq_sum_diag Θ hΘ]

/-- Under a one-factor congeneric model `X i = ν i + lam i * F + E i` (`hX`) for a probability
measure `μ`, with a square-integrable factor `F` (`hF`) and errors `E i` (`hE`), each error
uncorrelated with `F` (`hFE`), with specified factor spread `φ` (`hφ`) and error (co)spreads `Θ`
(`hΘ`), and positive total spread (`hpos`), coefficient omega lies in `[0, 1]`. -/
theorem coefficientOmega_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ}
    {ν : Fin k → ℝ} {lam : Fin k → ℝ} {F : Ω → ℝ} {E : Fin k → Ω → ℝ}
    (hX : ∀ i, X i = fun ω => ν i + lam i * F ω + E i ω)
    (hF : MemLp F 2 μ) (hE : ∀ i, MemLp (E i) 2 μ)
    (hFE : ∀ i, cov[F, E i; μ] = 0)
    {φ : ℝ} {Θ : Fin k → Fin k → ℝ}
    (hφ : Var[F; μ] = φ) (hΘ : ∀ i j, cov[E i, E j; μ] = Θ i j)
    (hpos : 0 < Var[fun ω => ∑ i, X i ω; μ]) :
    coefficientOmega lam φ Θ ∈ Set.Icc 0 1 := by
  rw [coefficientOmega_eq_variance_div_variance μ hX hF hE hFE hφ hΘ hpos, Set.mem_Icc]
  refine ⟨div_nonneg (variance_nonneg _ _) hpos.le, (div_le_one hpos).mpr ?_⟩
  rw [variance_sum_of_oneFactor μ hX hF hE hFE, ← variance_fun_sum hE, variance_const_mul]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

end MathlibExt.Probability.Statistics.Measurement

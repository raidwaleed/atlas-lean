/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Optimal division of counting time between source and background

For rates `R_g, R_b > 0` and times `t_g, t_b > 0`, assume that the gross count `N_g` and the
background count `N_b` are independent Poisson counts of means `R_g * t_g` and `R_b * t_b`. Then
the net rate `N_g / t_g - N_b / t_b` estimates `R_g - R_b` without bias, with variance
`R_g / t_g + R_b / t_b`. For a fixed total time `T = t_g + t_b`, this variance is smallest exactly
when `t_g / t_b = √(R_g / R_b)`.

## Main results

- `Domains.Physics.netCountRate_mean_variance`: the mean `R_g - R_b` and the variance
  `R_g / t_g + R_b / t_b` of the net rate.
- `Domains.Physics.optimalCountingTimeSplit`: at fixed total time `T > 0`, the function
  `R_g / t_g + R_b / t_b` on `{t_g, t_b > 0, t_g + t_b = T}` has a unique minimiser, characterised
  by `t_g / t_b = √(R_g / R_b)` and by `t_g = √R_g / (√R_g + √R_b) * T`; the minimum value is
  `(√R_g + √R_b) ^ 2 / T`; and equal division is optimal exactly when `R_g = R_b`.
- `Domains.Physics.optimalCountingTimeSplit_sourceBackground`: the page's statement, both results
  together.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u

namespace Domains.Physics

/-- A Poisson count, cast to `ℝ`, has its law's mean. -/
private lemma integral_natCast_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {m : ℝ≥0} (hX : HasLaw X (poissonMeasure m) P) : ∫ ω, (X ω : ℝ) ∂P = m := by
  have h := hX.integral_comp (f := fun n : ℕ => (n : ℝ)) Measurable.of_discrete.aestronglyMeasurable
  rw [integral_natCast_poissonMeasure] at h
  exact h

/-- A Poisson count, cast to `ℝ`, is square-integrable. -/
private lemma memLp_natCast_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {m : ℝ≥0} (hX : HasLaw X (poissonMeasure m) P) :
    MemLp (fun ω => (X ω : ℝ)) 2 P :=
  hX.memLp_comp ((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    (integrable_natCast_sq_poissonMeasure m))

/-- A Poisson count, cast to `ℝ`, has its law's mean as variance. -/
private lemma variance_natCast_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {m : ℝ≥0} (hX : HasLaw X (poissonMeasure m) P) :
    Var[fun ω => (X ω : ℝ); P] = m := by
  have h := variance_map (μ := P) (X := fun n : ℕ => (n : ℝ)) (Y := X)
    (hX.map_eq ▸ Measurable.of_discrete.aemeasurable) hX.aemeasurable
  rw [hX.map_eq, variance_natCast_poissonMeasure] at h
  rw [h]
  rfl

/-- **Mean and variance of a background-subtracted count rate.** Let `R_g > 0` be the gross
count rate (source plus background) and `R_b > 0` the background count rate, and count for times
`t_g > 0` and `t_b > 0`. On a measure space `(Ω, P)`, let `N_g` and `N_b` be independent
natural-valued random variables, `N_g` with the Poisson law of mean `R_g * t_g` and `N_b` with
the Poisson law of mean `R_b * t_b`. Then the net-rate estimate `r̂ = N_g / t_g - N_b / t_b` has
expectation `∫ r̂ ∂P = R_g - R_b`, so it is an unbiased estimate of `R_g - R_b`, and variance
`Var(r̂) = R_g / t_g + R_b / t_b`.

In Lean the means are `(R_g * t_g).toNNReal` and `(R_b * t_b).toNNReal`. They equal `R_g * t_g`
and `R_b * t_b`, since these products are positive. As `N_g` has a probability law, `P` is a
probability measure.

Sources: B. R. Pauw and S. Tardif, *The optimal division between sample and background
measurement time for photon counting experiments*, arXiv:1210.5329v1 (2012), Eqs. (1), (2) and
(6) (not read; unverified); MIT Department of Physics, *Poisson Statistics*, Experimental Physics
I & II "Junior Lab" lab guide, MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, Section I:
counting statistics of independent random events (not read; unverified). -/
public theorem netCountRate_mean_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {R_g R_b t_g t_b : ℝ} (hR_g : 0 < R_g) (hR_b : 0 < R_b) (ht_g : 0 < t_g) (ht_b : 0 < t_b)
    {N_g N_b : Ω → ℕ} (hN_g : HasLaw N_g (poissonMeasure (R_g * t_g).toNNReal) P)
    (hN_b : HasLaw N_b (poissonMeasure (R_b * t_b).toNNReal) P) (hind : IndepFun N_g N_b P) :
    ∫ ω, ((N_g ω : ℝ) / t_g - (N_b ω : ℝ) / t_b) ∂P = R_g - R_b ∧
      Var[fun ω => (N_g ω : ℝ) / t_g - (N_b ω : ℝ) / t_b; P] = R_g / t_g + R_b / t_b := by
  have hmg : ((R_g * t_g).toNNReal : ℝ) = R_g * t_g :=
    Real.coe_toNNReal _ (mul_pos hR_g ht_g).le
  have hmb : ((R_b * t_b).toNNReal : ℝ) = R_b * t_b :=
    Real.coe_toNNReal _ (mul_pos hR_b ht_b).le
  have : IsProbabilityMeasure P := hN_g.isProbabilityMeasure
  have hLg := memLp_natCast_of_hasLaw hN_g
  have hLb := memLp_natCast_of_hasLaw hN_b
  refine ⟨?_, ?_⟩
  · rw [integral_sub ((hLg.integrable one_le_two).div_const _)
      ((hLb.integrable one_le_two).div_const _), integral_div, integral_div,
      integral_natCast_of_hasLaw hN_g, integral_natCast_of_hasLaw hN_b, hmg, hmb]
    field_simp
  · have heq : (fun ω => (N_g ω : ℝ) / t_g - (N_b ω : ℝ) / t_b) =
        (fun ω => t_g⁻¹ * (N_g ω : ℝ)) + fun ω => (-t_b⁻¹) * (N_b ω : ℝ) := by
      funext ω
      simp only [Pi.add_apply]
      ring
    have hind' : (fun ω => t_g⁻¹ * (N_g ω : ℝ)) ⟂ᵢ[P] fun ω => (-t_b⁻¹) * (N_b ω : ℝ) :=
      hind.comp (φ := fun n : ℕ => t_g⁻¹ * (n : ℝ)) (ψ := fun n : ℕ => (-t_b⁻¹) * (n : ℝ))
        Measurable.of_discrete Measurable.of_discrete
    rw [heq, hind'.variance_add (hLg.const_mul _) (hLb.const_mul _), variance_const_mul,
      variance_const_mul, variance_natCast_of_hasLaw hN_g, variance_natCast_of_hasLaw hN_b,
      hmg, hmb]
    field_simp

/-- **Optimal division of a fixed counting time between source and background.** Let `R_g > 0`
be the gross count rate (source plus background) and `R_b > 0` the background count rate, and
fix a total time `T > 0`. Let `S` be the set of pairs `(t_g, t_b)` with `t_g > 0`, `t_b > 0` and
`t_g + t_b = T`, and let `σ² (t_g, t_b) = R_g / t_g + R_b / t_b` (`σsq` in Lean, a function of
the pair). Then:

1. `σ²` has a unique minimiser on `S`;
2. a pair in `S` minimises `σ²` on `S` if and only if `t_g / t_b = √(R_g / R_b)`;
3. a pair in `S` minimises `σ²` on `S` if and only if `t_g = √R_g / (√R_g + √R_b) * T`;
4. the least value of `σ²` on `S` is `(√R_g + √R_b) ^ 2 / T`;
5. equal division `(T / 2, T / 2)` minimises `σ²` on `S` if and only if `R_g = R_b`.

By `netCountRate_mean_variance`, `σ²` is the variance of `N_g / t_g - N_b / t_b` when `N_g` and
`N_b` are independent Poisson counts of means `R_g * t_g` and `R_b * t_b`.

Every denominator is positive on `S`, so Lean's convention `x / 0 = 0` plays no role.

Source: B. R. Pauw and S. Tardif, *The optimal division between sample and background
measurement time for photon counting experiments*, arXiv:1210.5329v1 (2012), Eqs. (1), (2) and
(6) (not read; unverified). -/
public theorem optimalCountingTimeSplit {R_g R_b T : ℝ} (hR_g : 0 < R_g) (hR_b : 0 < R_b)
    (hT : 0 < T) :
    let S : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = T}
    let σsq : ℝ × ℝ → ℝ := fun t => R_g / t.1 + R_b / t.2
    (∃! t, t ∈ S ∧ IsMinOn σsq S t) ∧
    (∀ t ∈ S, IsMinOn σsq S t ↔ t.1 / t.2 = √(R_g / R_b)) ∧
    (∀ t ∈ S, IsMinOn σsq S t ↔ t.1 = √R_g / (√R_g + √R_b) * T) ∧
    IsLeast (σsq '' S) ((√R_g + √R_b) ^ 2 / T) ∧
    (IsMinOn σsq S (T / 2, T / 2) ↔ R_g = R_b) := by
  intro S σsq
  rw [Real.sqrt_div hR_g.le]
  have ha : 0 < √R_g := Real.sqrt_pos.mpr hR_g
  have hb : 0 < √R_b := Real.sqrt_pos.mpr hR_b
  have hRga : R_g = √R_g ^ 2 := (Real.sq_sqrt hR_g.le).symm
  have hRbb : R_b = √R_b ^ 2 := (Real.sq_sqrt hR_b.le).symm
  have hab : R_g = R_b ↔ √R_g = √R_b := (Real.sqrt_inj hR_g.le hR_b.le).symm
  set a := √R_g
  set b := √R_b
  -- The excess of `σ²` over its least value is a square over a positive denominator.
  have key (t : ℝ × ℝ) (ht : t ∈ S) :
      σsq t - (a + b) ^ 2 / T = (a * t.2 - b * t.1) ^ 2 / (t.1 * t.2 * T) := by
    obtain ⟨hx, hy, hxy⟩ := ht
    simp only [σsq]
    rw [hRga, hRbb, ← hxy]
    field_simp
    ring
  have hden (t : ℝ × ℝ) (ht : t ∈ S) : 0 < t.1 * t.2 * T :=
    mul_pos (mul_pos ht.1 ht.2.1) hT
  have hge (t : ℝ × ℝ) (ht : t ∈ S) : (a + b) ^ 2 / T ≤ σsq t := by
    have h := key t ht
    have : 0 ≤ (a * t.2 - b * t.1) ^ 2 / (t.1 * t.2 * T) :=
      div_nonneg (sq_nonneg _) (hden t ht).le
    linarith
  have heq_iff (t : ℝ × ℝ) (ht : t ∈ S) : σsq t = (a + b) ^ 2 / T ↔ a * t.2 = b * t.1 := by
    rw [← sub_eq_zero, key t ht, div_eq_zero_iff, or_iff_left (hden t ht).ne', sq_eq_zero_iff,
      sub_eq_zero]
  let t₀ : ℝ × ℝ := (a / (a + b) * T, b / (a + b) * T)
  have ht₀ : t₀ ∈ S := by
    refine ⟨by positivity, by positivity, ?_⟩
    simp only [t₀]
    field_simp
  have hσt₀ : σsq t₀ = (a + b) ^ 2 / T := (heq_iff t₀ ht₀).mpr (by simp only [t₀]; ring)
  have hmin_iff (t : ℝ × ℝ) (ht : t ∈ S) : IsMinOn σsq S t ↔ σsq t = (a + b) ^ 2 / T := by
    constructor
    · intro h
      exact le_antisymm (hσt₀ ▸ isMinOn_iff.mp h t₀ ht₀) (hge t ht)
    · intro h
      exact isMinOn_iff.mpr fun s hs => h ▸ hge s hs
  have hfirst (t : ℝ × ℝ) (ht : t ∈ S) : a * t.2 = b * t.1 ↔ t.1 = a / (a + b) * T := by
    obtain ⟨hx, hy, hxy⟩ := ht
    have h2 : t.2 = T - t.1 := by linarith
    rw [h2, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hmin_first (t : ℝ × ℝ) (ht : t ∈ S) : IsMinOn σsq S t ↔ t.1 = a / (a + b) * T := by
    rw [hmin_iff t ht, heq_iff t ht, hfirst t ht]
  refine ⟨⟨t₀, ⟨ht₀, (hmin_iff t₀ ht₀).mpr hσt₀⟩, fun t ⟨ht, hmin⟩ => ?_⟩,
    fun t ht => ?_, hmin_first, ⟨⟨t₀, ht₀, hσt₀⟩, ?_⟩, ?_⟩
  · have h1 := (hmin_first t ht).mp hmin
    have h2 : t.2 = b / (a + b) * T := by
      have := ht.2.2
      rw [h1] at this
      field_simp at this ⊢
      linarith
    exact Prod.ext h1 h2
  · rw [hmin_iff t ht, heq_iff t ht, div_eq_div_iff ht.2.1.ne' hb.ne']
    constructor <;> intro h <;> linarith
  · rintro _ ⟨t, ht, rfl⟩
    exact hge t ht
  · have hhalf : ((T / 2, T / 2) : ℝ × ℝ) ∈ S := ⟨by positivity, by positivity, by ring⟩
    rw [hmin_iff _ hhalf, heq_iff _ hhalf, hab]
    constructor
    · intro h
      exact mul_right_cancel₀ (by positivity : T / 2 ≠ 0) h
    · intro h
      rw [h]

/-- **Optimal division of counting time between source and background.** Let `R_g > 0` be the
gross count rate (source plus background) and `R_b > 0` the background count rate.

1. For all counting times `t_g > 0` and `t_b > 0`, every measure space `(Ω, P)` with `Ω` in the
   universe `u`, and all independent natural-valued random variables `N_g` and `N_b` with Poisson
   laws of means `R_g * t_g` and `R_b * t_b`, the net-rate estimate `N_g / t_g - N_b / t_b` has
   expectation `R_g - R_b` and variance `σ² (t_g, t_b) = R_g / t_g + R_b / t_b`.
2. Fix a total time `T > 0`, let `S` be the set of pairs `(t_g, t_b)` with `t_g > 0`, `t_b > 0`
   and `t_g + t_b = T`, and let `σ²` be `σsq` in Lean, a function of the pair. Then `σ²` has a
   unique minimiser on `S`. A pair in `S` minimises `σ²` on `S` if and only if
   `t_g / t_b = √(R_g / R_b)`, and if and only if `t_g = √R_g / (√R_g + √R_b) * T`. The least
   value of `σ²` on `S` is `(√R_g + √R_b) ^ 2 / T`. Equal division `(T / 2, T / 2)` minimises
   `σ²` on `S` if and only if `R_g = R_b`.

In Lean the Poisson means are `(R_g * t_g).toNNReal` and `(R_b * t_b).toNNReal`. They equal
`R_g * t_g` and `R_b * t_b`, since these products are positive. Every denominator is positive, so
Lean's convention `x / 0 = 0` plays no role.

Sources: B. R. Pauw and S. Tardif, *The optimal division between sample and background
measurement time for photon counting experiments*, arXiv:1210.5329v1 (2012), Eqs. (1), (2) and
(6) (not read; unverified); MIT Department of Physics, *Poisson Statistics*, Experimental Physics
I & II "Junior Lab" lab guide, MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, Section I:
counting statistics of independent random events (not read; unverified). -/
public theorem optimalCountingTimeSplit_sourceBackground {R_g R_b : ℝ} (hR_g : 0 < R_g)
    (hR_b : 0 < R_b) :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (t_g t_b : ℝ) (N_g N_b : Ω → ℕ),
      0 < t_g → 0 < t_b → HasLaw N_g (poissonMeasure (R_g * t_g).toNNReal) P →
      HasLaw N_b (poissonMeasure (R_b * t_b).toNNReal) P → IndepFun N_g N_b P →
      ∫ ω, ((N_g ω : ℝ) / t_g - (N_b ω : ℝ) / t_b) ∂P = R_g - R_b ∧
        Var[fun ω => (N_g ω : ℝ) / t_g - (N_b ω : ℝ) / t_b; P] = R_g / t_g + R_b / t_b) ∧
    ∀ T : ℝ, 0 < T →
      let S : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 = T}
      let σsq : ℝ × ℝ → ℝ := fun t => R_g / t.1 + R_b / t.2
      (∃! t, t ∈ S ∧ IsMinOn σsq S t) ∧
      (∀ t ∈ S, IsMinOn σsq S t ↔ t.1 / t.2 = √(R_g / R_b)) ∧
      (∀ t ∈ S, IsMinOn σsq S t ↔ t.1 = √R_g / (√R_g + √R_b) * T) ∧
      IsLeast (σsq '' S) ((√R_g + √R_b) ^ 2 / T) ∧
      (IsMinOn σsq S (T / 2, T / 2) ↔ R_g = R_b) :=
  ⟨fun _ _ _ _ _ ht_g ht_b hN_g hN_b hind =>
      netCountRate_mean_variance hR_g hR_b ht_g ht_b hN_g hN_b hind,
    fun _ hT => optimalCountingTimeSplit hR_g hR_b hT⟩

end Domains.Physics

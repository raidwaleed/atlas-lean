/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
import MathlibExt.Probability.Distributions.CochranTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Exact weights and the generalized Q statistic in Mendelian randomization

In a two-sample summary-data analysis, `exactWeight` gives each ratio estimate a weight that
depends on the slope `b` and on both standard errors. `generalizedCochranQ` is the weighted sum of
squared deviations of the ratio estimates from `b`, `IsExactIVWEstimate` says that a slope
minimizes it, and `iterativeIVW` updates the weights starting from the first-order estimate.

## Main results

* `generalizedCochranQ_eq_sum_sq_div`: if every exposure association is nonzero, the statistic is
  the sum of the squared residuals `yⱼ - b xⱼ`, each divided by `σYⱼ² + b² σXⱼ²`.
* `exactWeightIVW_generalizedCochranQ`: take `L ≥ 2` variants with nonzero true exposure
  associations, positive standard errors, one common slope, no pleiotropy, and `2L` independent
  standard normal errors. Then the standardized residuals at the common slope are independent
  standard normal variables, the statistic at that slope has the chi-square law with `L` degrees of
  freedom, and for `0 < α < 1` the slopes at which the statistic is at most the upper `α` critical
  value of that law contain the common slope with probability `1 - α`. The theorem also states the
  residual form of the statistic and the special cases of the weights.

## References

* J. Bowden, F. Del Greco M, C. Minelli, Q. Zhao, D. A. Lawlor, N. A. Sheehan, J. Thompson and
  G. Davey Smith, "Improving the accuracy of two-sample summary-data Mendelian randomization:
  moving beyond the NOME assumption", International Journal of Epidemiology 48 (2019), 728–742,
  Boxes 1–3, https://doi.org/10.1093/ije/dyy258 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

namespace Domains.Biology.StatisticalGenetics.ExactWeightIVW

variable {ι : Type*}

/-- **Exact inverse-variance weight of a ratio estimate.** For real exposure associations `x`,
exposure standard errors `σX`, outcome standard errors `σY`, a slope `b` and a variant `j`, the
weight is `xⱼ² / (σYⱼ² + b² σXⱼ²)`. Division by zero gives zero.

Source: J. Bowden et al., International Journal of Epidemiology 48 (2019), 728–742, Boxes 2–3,
https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
noncomputable def exactWeight (x σX σY : ι → ℝ) (b : ℝ) (j : ι) : ℝ :=
  x j ^ 2 / (σY j ^ 2 + b ^ 2 * σX j ^ 2)

/-- **Second-order weight of a ratio estimate.** For real exposure and outcome associations `x`
and `y` with standard errors `σX` and `σY`, this is the exact weight of variant `j` at the slope
`yⱼ / xⱼ`, its own ratio estimate. Division by zero gives zero.

Source: J. Bowden et al., International Journal of Epidemiology 48 (2019), 728–742, Box 2,
https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
noncomputable def secondOrderWeight (x y σX σY : ι → ℝ) (j : ι) : ℝ :=
  exactWeight x σX σY (ratioEstimate x y j) j

variable [Fintype ι]

/-- **Generalized Cochran Q statistic.** For finitely many variants with real exposure and
outcome associations `x` and `y` and standard errors `σX` and `σY`, the statistic at the slope `b`
is `∑ⱼ wⱼ(b) (yⱼ / xⱼ - b)²`, where `wⱼ(b) = xⱼ² / (σYⱼ² + b² σXⱼ²)`. Division by zero gives zero,
and a variant with `xⱼ = 0` contributes zero. If every `xⱼ` is nonzero, the statistic equals
`∑ⱼ (yⱼ - b xⱼ)² / (σYⱼ² + b² σXⱼ²)` (`generalizedCochranQ_eq_sum_sq_div`).

Source: J. Bowden et al., International Journal of Epidemiology 48 (2019), 728–742, Box 3,
https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
noncomputable def generalizedCochranQ (x y σX σY : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ j, exactWeight x σX σY b j * (ratioEstimate x y j - b) ^ 2

/-- **Exact-weight inverse-variance-weighted estimate.** For finitely many variants with real
associations `x`, `y` and standard errors `σX`, `σY`, a real slope `b` is an exact estimate if it
minimizes the generalized Q statistic `Q(c) = ∑ⱼ wⱼ(c) (yⱼ / xⱼ - c)²` over all real slopes `c`,
where the weights `wⱼ(c) = xⱼ² / (σYⱼ² + c² σXⱼ²)` vary with the slope. Its heterogeneity statistic
is `Q(b)`, that is `generalizedCochranQ x y σX σY b`. Division by zero gives zero. Neither existence
nor uniqueness is asserted.

Source: J. Bowden et al., International Journal of Epidemiology 48 (2019), 728–742, Box 3,
https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
def IsExactIVWEstimate (x y σX σY : ι → ℝ) (b : ℝ) : Prop :=
  IsMinOn (generalizedCochranQ x y σX σY) Set.univ b

/-- **Iterative inverse-variance-weighted estimate.** For finitely many variants with real
associations `x`, `y` and standard errors `σX`, `σY`, step `0` is the first-order estimate
`ivw x y σY`, and step `i + 1` is the mean of the ratio estimates `yⱼ / xⱼ` with the exact weights
at the slope of step `i`. Division by zero gives zero. Convergence is not asserted.

Source: J. Bowden et al., International Journal of Epidemiology 48 (2019), 728–742, Boxes 2–3,
https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
noncomputable def iterativeIVW (x y σX σY : ι → ℝ) : ℕ → ℝ
  | 0 => ivw x y σY
  | i + 1 => weightedMean (exactWeight x σX σY (iterativeIVW x y σX σY i)) (ratioEstimate x y)

omit [Fintype ι] in
private theorem weight_mul_sq (x y σX σY : ι → ℝ) (b : ℝ) (j : ι) (hx : x j ≠ 0) :
    exactWeight x σX σY b j * (ratioEstimate x y j - b) ^ 2 =
      (y j - b * x j) ^ 2 / (σY j ^ 2 + b ^ 2 * σX j ^ 2) := by
  have h : x j ^ 2 * (y j / x j - b) ^ 2 = (y j - b * x j) ^ 2 := by
    rw [← mul_pow, mul_sub, mul_div_cancel₀ _ hx, mul_comm (x j) b]
  rw [exactWeight, ratioEstimate, div_mul_eq_mul_div, h]

/-- **Residual form of the generalized Cochran Q statistic.** For finitely many variants with
nonzero real exposure associations `x`, real outcome associations `y` and real standard errors `σX`
and `σY`, the statistic at every real slope `b` is `∑ⱼ (yⱼ - b xⱼ)² / (σYⱼ² + b² σXⱼ²)`. Division
by zero gives zero.

Source: J. Bowden et al., International Journal of Epidemiology 48 (2019), 728–742, Box 3,
https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
theorem generalizedCochranQ_eq_sum_sq_div (x y σX σY : ι → ℝ) (b : ℝ) (hx : ∀ j, x j ≠ 0) :
    generalizedCochranQ x y σX σY b =
      ∑ j, (y j - b * x j) ^ 2 / (σY j ^ 2 + b ^ 2 * σX j ^ 2) :=
  Finset.sum_congr rfl fun j _ => weight_mul_sq x y σX σY b j (hx j)

private theorem hasLaw_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e h : Ω → ℝ} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (he : HasLaw e (gaussianReal 0 1) P) (hh : HasLaw h (gaussianReal 0 1) P)
    (hind : IndepFun e h P) :
    HasLaw (fun ω => a * e ω - b * h ω) (gaussianReal 0 1) P := by
  have h1 := gaussianReal_const_mul he a
  have h2 := gaussianReal_const_mul hh (-b)
  have hi : IndepFun (fun ω => a * e ω) (fun ω => -b * h ω) P :=
    hind.comp (measurable_const_mul a) (measurable_const_mul (-b))
  have h3 := gaussianReal_add_gaussianReal_of_indepFun hi h1 h2
  refine ⟨(he.aemeasurable.const_mul a).sub (hh.aemeasurable.const_mul b), ?_⟩
  have hfun : (fun ω => a * e ω - b * h ω) =
      (fun ω => a * e ω) + fun ω => -b * h ω := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [hfun, h3]
  congr 1
  · simp
  · refine NNReal.eq ?_
    simpa using hab

private theorem iIndepFun_residual {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε η : Fin L → Ω → ℝ} (a b : Fin L → ℝ)
    (hε : ∀ j, HasLaw (ε j) (gaussianReal 0 1) P) (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hind : iIndepFun (Sum.elim ε η) P) :
    iIndepFun (fun j ω => a j * ε j ω - b j * η j ω) P := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hW : HasGaussianLaw (fun ω i => Sum.elim ε η i ω) P :=
    hind.hasGaussianLaw fun i => by
      cases i with
      | inl j => exact (hε j).hasGaussianLaw
      | inr j => exact (hη j).hasGaussianLaw
  let T : ((Fin L ⊕ Fin L) → ℝ) →L[ℝ] (Fin L → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      a j • ContinuousLinearMap.proj (Sum.inl j) - b j • ContinuousLinearMap.proj (Sum.inr j)
  have hZ : HasGaussianLaw (fun ω j => a j * ε j ω - b j * η j ω) P := hW.map_fun T
  refine hZ.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
  have hε2 : ∀ j, MemLp (ε j) 2 P := fun j => (hε j).hasGaussianLaw.memLp_two
  have hη2 : ∀ j, MemLp (η j) 2 P := fun j => (hη j).hasGaussianLaw.memLp_two
  have h11 : cov[ε i, ε j; P] = 0 :=
    (hind.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simpa using hij)).covariance_eq_zero
      (hε2 i) (hε2 j)
  have h12 : cov[ε i, η j; P] = 0 :=
    (hind.indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp)).covariance_eq_zero
      (hε2 i) (hη2 j)
  have h21 : cov[η i, ε j; P] = 0 :=
    (hind.indepFun (i := Sum.inr i) (j := Sum.inl j) (by simp)).covariance_eq_zero
      (hη2 i) (hε2 j)
  have h22 : cov[η i, η j; P] = 0 :=
    (hind.indepFun (i := Sum.inr i) (j := Sum.inr j) (by simpa using hij)).covariance_eq_zero
      (hη2 i) (hη2 j)
  rw [covariance_fun_sub_fun_sub ((hε2 i).const_mul (a i)) ((hη2 i).const_mul (b i))
    ((hε2 j).const_mul (a j)) ((hη2 j).const_mul (b j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h11, h12, h21, h22]
  ring

/-- **Exact weights and the generalized Q statistic in two-sample Mendelian randomization.**
Consider `L ≥ 2` variants with nonzero true exposure associations `γⱼ`, positive standard errors
`σXⱼ` and `σYⱼ`, and a common slope `β`. On a measure space let the `2L` errors `εⱼ`, `ηⱼ` be
independent standard normal variables, and let the estimates be `xⱼ = γⱼ + σXⱼ ηⱼ` for the exposure
and `yⱼ = β γⱼ + σYⱼ εⱼ` for the outcome. Write `Q(b)` for `generalizedCochranQ x y σX σY b`.
Division by zero gives zero.

1. Almost surely every `xⱼ` is nonzero. Whenever every `xⱼ` is nonzero,
   `Q(b) = ∑ⱼ (yⱼ - b xⱼ)² / (σYⱼ² + b² σXⱼ²)` for every real `b`.
2. The exact weight at slope `0` is the first-order weight `xⱼ² / σYⱼ²`. The second-order weight is
   the exact weight at the slope `yⱼ / xⱼ`. The iteration starts at the first-order estimate
   `ivw x y σY`, and each further step is `(∑ⱼ wⱼ (yⱼ / xⱼ)) / ∑ⱼ wⱼ` with the exact weights `wⱼ`
   at the slope of the previous step.
3. A real slope `b` is an exact estimate if and only if `Q(b) ≤ Q(c)` for every real `c`.
4. The residuals `(yⱼ - β xⱼ) / √(σYⱼ² + β² σXⱼ²)` at the common slope are independent and standard
   normal, and `Q(β)` has the chi-square law with `L` degrees of freedom.
5. For `0 < α < 1`, with `q` the upper `α` critical value of that law, the set `{b | Q(b) ≤ q}`
   contains `β` with probability `1 - α`.

The proof does not use that the `γⱼ` are nonzero; this is a hypothesis of the model. The use of a
chi-square quantile with `L - 1` degrees of freedom at the exact estimate is not stated here.

Source: J. Bowden et al., "Improving the accuracy of two-sample summary-data Mendelian
randomization: moving beyond the NOME assumption", International Journal of Epidemiology 48 (2019),
728–742, Boxes 1–3, https://doi.org/10.1093/ije/dyy258 (not read; unverified). -/
theorem exactWeightIVW_generalizedCochranQ {L : ℕ} (hL : 2 ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ σX σY : Fin L → ℝ) (β : ℝ) (_hγ : ∀ j, γ j ≠ 0)
    (hσX : ∀ j, 0 < σX j) (hσY : ∀ j, 0 < σY j)
    (ε η : Fin L → Ω → ℝ)
    (hε : ∀ j, HasLaw (ε j) (gaussianReal 0 1) P) (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hind : iIndepFun (Sum.elim ε η) P) :
    let x := fun ω j => γ j + σX j * η j ω
    let y := fun ω j => β * γ j + σY j * ε j ω
    let Q := fun ω => generalizedCochranQ (x ω) (y ω) σX σY
    let Z := fun j ω => (y ω j - β * x ω j) / √(σY j ^ 2 + β ^ 2 * σX j ^ 2)
    ((∀ᵐ ω ∂P, ∀ j, x ω j ≠ 0) ∧
      ∀ ω, (∀ j, x ω j ≠ 0) → ∀ b,
        Q ω b = ∑ j, (y ω j - b * x ω j) ^ 2 / (σY j ^ 2 + b ^ 2 * σX j ^ 2)) ∧
    (∀ ω, (∀ j, exactWeight (x ω) σX σY 0 j = x ω j ^ 2 / σY j ^ 2) ∧
      (∀ j, secondOrderWeight (x ω) (y ω) σX σY j =
        exactWeight (x ω) σX σY (y ω j / x ω j) j) ∧
      iterativeIVW (x ω) (y ω) σX σY 0 = ivw (x ω) (y ω) σY ∧
      ∀ i, iterativeIVW (x ω) (y ω) σX σY (i + 1) =
        (∑ j, exactWeight (x ω) σX σY (iterativeIVW (x ω) (y ω) σX σY i) j *
            (y ω j / x ω j)) /
          ∑ j, exactWeight (x ω) σX σY (iterativeIVW (x ω) (y ω) σX σY i) j) ∧
    (∀ ω b, IsExactIVWEstimate (x ω) (y ω) σX σY b ↔ ∀ c, Q ω b ≤ Q ω c) ∧
    (iIndepFun Z P ∧ (∀ j, HasLaw (Z j) (gaussianReal 0 1) P) ∧
      HasLaw (fun ω => Q ω β) (chiSquareMeasure L) P) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      P {ω | β ∈ {b | Q ω b ≤ chiSquareCriticalValue L α}} = ENNReal.ofReal (1 - α) := by
  intro x y Q Z
  have hL0 : 0 < L := by omega
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hd : ∀ j, 0 < σY j ^ 2 + β ^ 2 * σX j ^ 2 := fun j => by
    have := hσY j
    positivity
  have hx : ∀ᵐ ω ∂P, ∀ j, x ω j ≠ 0 := by
    refine ae_all_iff.2 fun j => ?_
    have hne : ∀ᵐ z ∂gaussianReal 0 1, z ∉ ({-γ j / σX j} : Set ℝ) := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
    rw [← (hη j).map_eq] at hne
    filter_upwards [ae_of_ae_map (hη j).aemeasurable hne] with ω hω h0
    have h0' : γ j + σX j * η j ω = 0 := h0
    refine hω (Set.mem_singleton_iff.2 ?_)
    rw [eq_div_iff (hσX j).ne']
    linarith
  have hform : ∀ ω, (∀ j, x ω j ≠ 0) → ∀ b,
      Q ω b = ∑ j, (y ω j - b * x ω j) ^ 2 / (σY j ^ 2 + b ^ 2 * σX j ^ 2) :=
    fun ω h b => generalizedCochranQ_eq_sum_sq_div (x ω) (y ω) σX σY b h
  have hZ : Z = fun j ω => σY j / √(σY j ^ 2 + β ^ 2 * σX j ^ 2) * ε j ω -
      β * σX j / √(σY j ^ 2 + β ^ 2 * σX j ^ 2) * η j ω := by
    funext j ω
    simp only [Z, x, y]
    ring
  have hZind : iIndepFun Z P := by
    rw [hZ]
    exact iIndepFun_residual _ _ hε hη hind
  have hZlaw : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P := by
    intro j
    rw [hZ]
    refine hasLaw_residual ?_ (hε j) (hη j)
      (hind.indepFun (i := Sum.inl j) (j := Sum.inr j) (by simp))
    rw [div_pow, div_pow, Real.sq_sqrt (hd j).le, ← add_div, mul_pow]
    exact div_self (hd j).ne'
  have hsum : HasLaw (fun ω => ∑ j, Z j ω ^ 2) (chiSquareMeasure L) P := by
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL0⟩, Finset.mem_univ _⟩
    have h : HasLaw (fun z : Fin L → ℝ => ∑ j, z j ^ 2) (chiSquareMeasure L)
        (Measure.pi fun _ => gaussianReal 0 1) :=
      ⟨(Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).pow_const 2).aemeasurable, by
        simpa using pi_gaussianReal_map_sum_sq hne⟩
    exact h.fun_comp (hZind.hasLaw_pi hZlaw)
  have hQ : HasLaw (fun ω => Q ω β) (chiSquareMeasure L) P := by
    refine hsum.congr ?_
    filter_upwards [hx] with ω hω
    rw [hform ω hω β]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Z]
    rw [div_pow, Real.sq_sqrt (hd j).le]
  refine ⟨⟨hx, hform⟩, fun ω => ⟨fun j => by simp [exactWeight], fun j => rfl, rfl, fun i => rfl⟩,
    fun ω b => isMinOn_univ_iff, ⟨hZind, hZlaw, hQ⟩, fun α hα => ?_⟩
  have hc := measure_chiSquareCriticalValue_lt_of_hasLaw hQ hL0 hα
  have hset : {ω | β ∈ {b | Q ω b ≤ chiSquareCriticalValue L α}} =
      {ω | chiSquareCriticalValue L α < Q ω β}ᶜ := by
    ext ω
    simp
  rw [hset, prob_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hQ.aemeasurable), hc,
    ENNReal.ofReal_sub _ hα.1.le, ENNReal.ofReal_one]

end Domains.Biology.StatisticalGenetics.ExactWeightIVW

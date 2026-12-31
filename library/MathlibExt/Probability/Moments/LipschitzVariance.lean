/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.EMetricSpace.Lipschitz
import MathlibExt.Probability.Statistics.FiniteMeanSquaredError
import MathlibExt.Topology.MetricSpace.Lipschitz.BoundedProduct
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The variance of a Lipschitz function of a random variable

How much can a function change the variance of a random variable? If $X$ is square integrable and
$f$ is $L$-Lipschitz on a set holding the values of $X$, then
$\mathrm{Var}(f(X)) \le L^2 \mathrm{Var}(X)$. The square is $2C$-Lipschitz on $[-C, C]$, so a
random variable with $|X| \le C$ has $\mathrm{Var}(X^2) \le 4C^2 \mathrm{Var}(X)$.

* `variance_comp_le_of_lipschitzWith`, `variance_comp_le_of_lipschitzOnWith`: the bound for a
  square-integrable random variable, for $f$ Lipschitz on the line or on a set holding its values.
* `lipschitzOnWith_sq_Icc`: the square is $2C$-Lipschitz on $[-C, C]$.
* `variance_sq_le`: $\mathrm{Var}(X^2) \le 4C^2 \mathrm{Var}(X)$ when $|X| \le C$ almost surely.
* `sum_mul_comp_sub_sq_le`, `sum_mul_sq_sub_sq_le`: the same bounds for a finite distribution,
  written with sums, as for a transition vector and a value vector.

**Reading.** The variance is the least mean squared deviation from a constant. For $f$ Lipschitz on
the line, comparing $f(X)$ with the constant $f(\mathbb E X)$ gives the bound: each deviation
$|f(X) - f(\mathbb E X)|$ is at most $L|X - \mathbb E X|$. A function Lipschitz on a set extends to
a function on the line with the same constant, equal to it on the set.

## Conventions

Variances are Mathlib's `variance`, which is zero for a random variable outside $L^2$; the
hypotheses make the random variables square integrable.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The variance of a Lipschitz function of a random variable: on a probability space, let $X$ be
a square-integrable real random variable and $f$ an $L$-Lipschitz function on the real line. Then
$\mathrm{Var}(f(X)) \le L^2 \mathrm{Var}(X)$.**

Source: derived here. -/
theorem variance_comp_le_of_lipschitzWith [IsProbabilityMeasure μ] {X : Ω → ℝ} {f : ℝ → ℝ}
    {L : NNReal} (hX : MemLp X 2 μ) (hf : LipschitzWith L f) :
    Var[fun ω ↦ f (X ω); μ] ≤ (L : ℝ) ^ 2 * Var[X; μ] := by
  have hfX : AEStronglyMeasurable (fun ω ↦ f (X ω)) μ :=
    hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2) μ :=
    (hX.sub (memLp_const (μ[X]))).integrable_sq
  calc Var[fun ω ↦ f (X ω); μ] = Var[fun ω ↦ f (X ω) - f (μ[X]); μ] :=
        (variance_sub_const hfX _).symm
    _ ≤ μ[(fun ω ↦ f (X ω) - f (μ[X])) ^ 2] :=
        variance_le_expectation_sq (hfX.sub aestronglyMeasurable_const)
    _ ≤ ∫ ω, (L : ℝ) ^ 2 * (X ω - μ[X]) ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
          (hsq.const_mul _) (Filter.Eventually.of_forall fun ω ↦ ?_)
        have h := hf.dist_le_mul (X ω) (μ[X])
        rw [Real.dist_eq, Real.dist_eq] at h
        simp only [Pi.pow_apply]
        rw [← sq_abs, ← sq_abs (X ω - μ[X]), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (L : ℝ) ^ 2 * Var[X; μ] := by
        rw [integral_const_mul, variance_eq_integral hX.aestronglyMeasurable.aemeasurable]

/-- **The variance of a function Lipschitz on the values of a random variable: on a
probability space, let $X$ be a square-integrable real random variable with values almost surely in
a set $s$, and $f$ an $L$-Lipschitz function on $s$. Then
$\mathrm{Var}(f(X)) \le L^2 \mathrm{Var}(X)$.**

Source: derived here, from the case of the whole line through a Lipschitz extension of $f$. -/
theorem variance_comp_le_of_lipschitzOnWith [IsProbabilityMeasure μ] {X : Ω → ℝ} {f : ℝ → ℝ}
    {s : Set ℝ} {L : NNReal} (hX : MemLp X 2 μ) (hXs : ∀ᵐ ω ∂μ, X ω ∈ s)
    (hf : LipschitzOnWith L f s) :
    Var[fun ω ↦ f (X ω); μ] ≤ (L : ℝ) ^ 2 * Var[X; μ] := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have he : (fun ω ↦ f (X ω)) =ᵐ[μ] fun ω ↦ g (X ω) := by
    filter_upwards [hXs] with ω hω
    exact hfg hω
  rw [variance_congr he]
  exact variance_comp_le_of_lipschitzWith hX hg

/-- **The square is $2C$-Lipschitz on $[-C, C]$: for $C \ge 0$, the map $x \mapsto x^2$ is
Lipschitz with constant $2C$ on the interval $[-C, C]$.**

Source: derived here, as the product of the identity with itself. -/
theorem lipschitzOnWith_sq_Icc {C : ℝ} (hC : 0 ≤ C) :
    LipschitzOnWith ⟨2 * C, by positivity⟩ (fun x : ℝ ↦ x ^ 2) (Set.Icc (-C) C) := by
  have hl : LipschitzOnWith 1 (fun x : ℝ ↦ x) (Set.Icc (-C) C) := LipschitzWith.id.lipschitzOnWith
  have hb : ∀ x ∈ Set.Icc (-C) C, |x| ≤ ((⟨C, hC⟩ : NNReal) : ℝ) := fun x hx ↦ abs_le.2 hx
  have h := hl.mul_of_abs_le hl hb hb
  have hK : (⟨C, hC⟩ * 1 + ⟨C, hC⟩ * 1 : NNReal) = ⟨2 * C, by positivity⟩ := by
    apply NNReal.eq
    change C * 1 + C * 1 = 2 * C
    ring
  have hf : (fun x : ℝ ↦ x * x) = fun x ↦ x ^ 2 := funext fun x ↦ by ring
  rw [hK, hf] at h
  exact h

/-- **The variance of the square of a bounded random variable: on a probability space, let $X$ be a
real random variable, almost everywhere strongly measurable, with $|X| \le C$ almost surely. Then
$\mathrm{Var}(X^2) \le 4C^2 \mathrm{Var}(X)$.**

Source: derived here. -/
theorem variance_sq_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {C : ℝ}
    (hX : AEStronglyMeasurable X μ) (hC : ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    Var[fun ω ↦ X ω ^ 2; μ] ≤ 4 * C ^ 2 * Var[X; μ] := by
  have hC0 : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := hC.exists
    exact (abs_nonneg _).trans hω
  have hL : MemLp X 2 μ := MemLp.of_bound hX C (by simpa [Real.norm_eq_abs] using hC)
  have hXs : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-C) C := by
    filter_upwards [hC] with ω hω
    exact abs_le.1 hω
  have h := variance_comp_le_of_lipschitzOnWith hL hXs (lipschitzOnWith_sq_Icc hC0)
  change _ ≤ (2 * C) ^ 2 * _ at h
  linarith [show (2 * C) ^ 2 = 4 * C ^ 2 by ring]

/-! ### Finite distributions -/

/-- **The variance of a Lipschitz function of a finite distribution: for nonnegative weights $p_i$
with sum $1$, values $v_i$ in a set $s$ and an $L$-Lipschitz function $f$ on $s$,
$\sum_i p_i (f(v_i) - \overline{f(v)})^2 \le L^2 \sum_i p_i (v_i - \bar v)^2$, where the bars are
the means under the weights $p$.**

Source: derived here, through a Lipschitz extension of $f$ to the line. -/
theorem sum_mul_comp_sub_sq_le {ι : Type*} (t : Finset ι) {p v : ι → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    {L : NNReal} (hp : ∀ i ∈ t, 0 ≤ p i) (hp1 : ∑ i ∈ t, p i = 1) (hv : ∀ i ∈ t, v i ∈ s)
    (hf : LipschitzOnWith L f s) :
    ∑ i ∈ t, p i * (f (v i) - ∑ j ∈ t, p j * f (v j)) ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ i ∈ t, p i * (v i - ∑ j ∈ t, p j * v j) ^ 2 := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hfv : ∀ i ∈ t, f (v i) = g (v i) := fun i hi ↦ hfg (hv i hi)
  have hmean : ∑ j ∈ t, p j * f (v j) = ∑ j ∈ t, p j * g (v j) :=
    sum_congr rfl fun j hj ↦ by rw [hfv j hj]
  have houter : ∑ i ∈ t, p i * (f (v i) - ∑ j ∈ t, p j * g (v j)) ^ 2 =
      ∑ i ∈ t, p i * (g (v i) - ∑ j ∈ t, p j * g (v j)) ^ 2 :=
    sum_congr rfl fun i hi ↦ by rw [hfv i hi]
  rw [hmean, houter]
  have hmin : ∑ i ∈ t, p i * (g (v i) - ∑ j ∈ t, p j * g (v j)) ^ 2 ≤
      ∑ i ∈ t, p i * (g (v i) - g (∑ j ∈ t, p j * v j)) ^ 2 := by
    have hp1' : ∑ i : t, p i = 1 := (Finset.sum_coe_sort t p).trans hp1
    have h := MathlibExt.Probability.FiniteProbability.variance_le_expectation_sq_sub hp1'
      (fun i : t ↦ g (v i)) (g (∑ j ∈ t, p j * v j))
    simp only [MathlibExt.Probability.FiniteProbability.variance,
      MathlibExt.Probability.FiniteProbability.expectation] at h
    rwa [Finset.sum_coe_sort t (fun i ↦ p i * g (v i)),
      Finset.sum_coe_sort t (fun i ↦ p i * (g (v i) - ∑ j ∈ t, p j * g (v j)) ^ 2),
      Finset.sum_coe_sort t (fun i ↦ p i * (g (v i) - g (∑ j ∈ t, p j * v j)) ^ 2)] at h
  refine hmin.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have h := hg.dist_le_mul (v i) (∑ j ∈ t, p j * v j)
  rw [Real.dist_eq, Real.dist_eq] at h
  have h2 : (g (v i) - g (∑ j ∈ t, p j * v j)) ^ 2 ≤
      (L : ℝ) ^ 2 * (v i - ∑ j ∈ t, p j * v j) ^ 2 := by
    rw [← sq_abs, ← sq_abs (v i - _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [hp i hi]

/-- **The variance of the square of a bounded finite distribution: for nonnegative weights $p_i$
with sum $1$ and values $|v_i| \le C$,
$\sum_i p_i (v_i^2 - \overline{v^2})^2 \le 4C^2 \sum_i p_i (v_i - \bar v)^2$, where the bars are the
means under the weights $p$.**

Source: derived here. -/
theorem sum_mul_sq_sub_sq_le {ι : Type*} (t : Finset ι) {p v : ι → ℝ} {C : ℝ}
    (hp : ∀ i ∈ t, 0 ≤ p i) (hp1 : ∑ i ∈ t, p i = 1) (hC0 : 0 ≤ C) (hv : ∀ i ∈ t, |v i| ≤ C) :
    ∑ i ∈ t, p i * (v i ^ 2 - ∑ j ∈ t, p j * v j ^ 2) ^ 2 ≤
      4 * C ^ 2 * ∑ i ∈ t, p i * (v i - ∑ j ∈ t, p j * v j) ^ 2 := by
  have h := sum_mul_comp_sub_sq_le t hp hp1 (fun i hi ↦ abs_le.1 (hv i hi))
    (lipschitzOnWith_sq_Icc hC0)
  change _ ≤ (2 * C) ^ 2 * _ at h
  linarith [show (2 * C) ^ 2 = 4 * C ^ 2 by ring]

end ProbabilityTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.HasLaw
public import MathlibExt.InformationTheory.MeasurePinsker
public import MathlibExt.Probability.HoeffdingBounded

/-!
# The robust Scheffé test between two distributions

Let `q₀` and `q₁` be probability measures on a finite set `X` in which singletons are
measurable, so every subset is measurable and `q(x)` means `q {x}`. Their *Scheffé set* is
`A = {x | q₁(x) < q₀(x)}`. The *Scheffé test* on a sample `x₁, …, xₙ` favours `q₀` iff the
fraction of the sample lying in `A` is at least `(q₀(A) + q₁(A)) / 2`, and favours `q₁`
otherwise.

## Main results

* `totalVariationDist_eq_measureReal_sub_measureReal`: Scheffé's identity
  `q₀(A) - q₁(A) = d_TV(q₀, q₁)` on a finite set, where `d_TV` is the supremum distance
  `totalVariationDist`.
* `scheffeTest_error_le`: if the sample is independent with every observation of law `p`, and
  `d_TV(p, q₀) + γ ≤ d_TV(q₀, q₁) / 2` for some `γ ≥ 0`, the test favours `q₁` with probability
  at most `exp (-2 n γ²)`.

The proof runs as follows. `A` is a Hahn set for the pair (`q₁ ≤ q₀` on subsets of `A` and
`q₀ ≤ q₁` on subsets of its complement, comparing singletons), which gives Scheffé's identity
through `MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition`. Then
`p(A) ≥ q₀(A) - d_TV(p, q₀)` is at least the midpoint plus `γ`. For `n > 0` the fraction is the
average of the indicators of `A` along the sample, which are independent with values in `[0, 1]`
and mean `p(A)`, and the lower-tail Hoeffding bound for averages
(`HoeffdingBounded.measureReal_avg_sub_le_neg_le`) bounds the probability that it falls at least
`γ` below that mean. For `n = 0` the fraction is `0/0 = 0` in Lean and the bound is `1`.

## References

* L. Devroye and G. Lugosi, *Combinatorial Methods in Density Estimation*, Springer, 2001
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.TotalVariationDistance

namespace MathlibExt.Probability.Statistics.RobustScheffeTest

variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- On a finite set with measurable singletons, for finite measures `q₀` and `q₁`,
`q₁ s ≤ q₀ s` when `q₁.real {x} ≤ q₀.real {x}` for every `x ∈ s`. -/
private lemma measure_le_of_forall_singleton {q₀ q₁ : Measure X} [IsFiniteMeasure q₀]
    [IsFiniteMeasure q₁] {s : Set X} (hs : ∀ x ∈ s, q₁.real {x} ≤ q₀.real {x}) :
    q₁ s ≤ q₀ s := by
  classical
  have hF := Set.toFinite s
  rw [← hF.coe_toFinset, ← sum_measure_singleton (μ := q₁), ← sum_measure_singleton (μ := q₀)]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := hs x (hF.mem_toFinset.mp hx)
  rw [measureReal_def, measureReal_def] at h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-- The Scheffé set `{x | q₁(x) < q₀(x)}` is a Hahn set for `(q₁, q₀)`: `q₁ ≤ q₀` on its
subsets and `q₀ ≤ q₁` on subsets of its complement. -/
private lemma isHahnDecomposition_scheffeSet (q₀ q₁ : Measure X) [IsFiniteMeasure q₀]
    [IsFiniteMeasure q₁] : IsHahnDecomposition q₁ q₀ {x | q₁.real {x} < q₀.real {x}} := by
  have hA : MeasurableSet {x | q₁.real {x} < q₀.real {x}} := (Set.toFinite _).measurableSet
  refine ⟨hA, Measure.le_iff'.mpr fun t => ?_, Measure.le_iff'.mpr fun t => ?_⟩
  · rw [Measure.restrict_apply' hA, Measure.restrict_apply' hA]
    exact measure_le_of_forall_singleton fun x hx => le_of_lt hx.2
  · rw [Measure.restrict_apply' hA.compl, Measure.restrict_apply' hA.compl]
    exact measure_le_of_forall_singleton fun x hx => le_of_not_gt hx.2

/-- **Scheffé's identity on a finite set.** Let $q_0, q_1$ be probability measures on a finite
measurable space $X$ in which singletons are measurable, and let
$A = \{x : q_1(\{x\}) < q_0(\{x\})\}$ be their Scheffé set. Then
$q_0(A) - q_1(A) = d_{TV}(q_0, q_1)$, where
$d_{TV}(q_0, q_1) = \sup_B |q_0(B) - q_1(B)|$ over measurable sets $B$
(`totalVariationDist`); the masses are real numbers.

Source: the setting of the robust Scheffé test in L. Devroye and G. Lugosi, *Combinatorial
Methods in Density Estimation*, Springer, 2001 (not read; unverified). Proof (derived here):
comparing singletons, `q₁ ≤ q₀` on subsets of $A$ and `q₀ ≤ q₁` on subsets of its complement,
so $A$ is a Hahn set and attains the supremum
(`MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition`). -/
theorem totalVariationDist_eq_measureReal_sub_measureReal (q₀ q₁ : Measure X)
    [IsProbabilityMeasure q₀] [IsProbabilityMeasure q₁] :
    totalVariationDist q₀ q₁ =
      q₀.real {x | q₁.real {x} < q₀.real {x}} - q₁.real {x | q₁.real {x} < q₀.real {x}} := by
  rw [totalVariationDist_comm]
  exact MathlibExt.InformationTheory.MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition
    (isHahnDecomposition_scheffeSet q₀ q₁)

/-- **Robust Scheffé test.** Let $q_0, q_1, p$ be probability measures on a finite measurable
space $X$ in which singletons are measurable, and let $A = \{x : q_1(\{x\}) < q_0(\{x\})\}$ be
the Scheffé set of $q_0, q_1$ (so $q_0(A) - q_1(A) = d_{TV}(q_0, q_1)$,
`totalVariationDist_eq_measureReal_sub_measureReal`), where $d_{TV}$ is the supremum distance
`totalVariationDist`. Let $Y_1, \dots, Y_n$ be independent random variables on $(\Omega, P)$,
each with law $p$ (`HasLaw`: almost everywhere measurable, with image measure $p$). The Scheffé
test favours $q_1$ when the fraction $\hat\mu_n(A) = \#\{i : Y_i \in A\} / n$ of the sample in
$A$ is strictly below the midpoint $(q_0(A) + q_1(A))/2$, and favours $q_0$ otherwise (ties go
to $q_0$). If $d_{TV}(p, q_0) + \gamma \le d_{TV}(q_0, q_1)/2$ for some $\gamma \ge 0$, then
$$P(\hat\mu_n(A) < (q_0(A) + q_1(A))/2) \le e^{-2 n \gamma^2}.$$

Independence makes $P$ a probability measure. Degenerate cases: for $n = 0$ Lean's division
gives $\hat\mu_0(A) = 0/0 = 0$, and the bound is $e^0 = 1$, which holds trivially. If
$q_0 = q_1$ then $A = \emptyset$, $d_{TV}(q_0, q_1) = 0$, the hypothesis forces $\gamma = 0$,
and the bound is $1$; for $\gamma = 0$ in general the bound is $1$.

Source: L. Devroye and G. Lugosi, *Combinatorial Methods in Density Estimation*, Springer, 2001
(not read; unverified). Proof: $p(A) \ge q_0(A) - d_{TV}(p, q_0)$ is at least the midpoint plus
$\gamma$ by Scheffé's identity and the hypothesis; for $n > 0$, the lower-tail Hoeffding bound
for the average of the independent indicators of $A$ (values in $[0, 1]$, mean $p(A)$) gives the
bound. -/
theorem scheffeTest_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (q₀ q₁ p : Measure X) [IsProbabilityMeasure q₀] [IsProbabilityMeasure q₁]
    [IsProbabilityMeasure p] {A : Set X} (hA : A = {x | q₁.real {x} < q₀.real {x}})
    {n : ℕ} {Y : Fin n → Ω → X} (h_indep : iIndepFun Y P) (h_law : ∀ i, HasLaw (Y i) p P)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (h_close : totalVariationDist p q₀ + γ ≤ totalVariationDist q₀ q₁ / 2) :
    P.real {ω | ({i | Y i ω ∈ A}.ncard : ℝ) / n < (q₀.real A + q₁.real A) / 2} ≤
      exp (-2 * n * γ ^ 2) := by
  classical
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, exp_zero]
    exact measureReal_le_one
  have hAm : MeasurableSet A := (Set.toFinite A).measurableSet
  have hind : Measurable (A.indicator (1 : X → ℝ)) := measurable_one.indicator hAm
  -- The indicators of `A` along the sample.
  let Z : Fin n → Ω → ℝ := fun i ω => A.indicator 1 (Y i ω)
  have hZind : iIndepFun Z P := h_indep.comp (fun _ => A.indicator (1 : X → ℝ)) fun _ => hind
  have hZmeas : ∀ i, AEMeasurable (Z i) P := fun i =>
    hind.comp_aemeasurable (h_law i).aemeasurable
  have hZrange : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by
      by_cases h : Y i ω ∈ A <;> simp [Z, h]
  have hmean : ∀ i, P[Z i] = p.real A := fun i => by
    have h := (h_law i).integral_comp (f := A.indicator (1 : X → ℝ)) hind.aestronglyMeasurable
    rw [integral_indicator_one hAm] at h
    exact h
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : (1 / n : ℝ) * ∑ i, P[Z i] = p.real A := by
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hfrac : ∀ ω, ({i | Y i ω ∈ A}.ncard : ℝ) / n = (1 / n : ℝ) * ∑ i, Z i ω := by
    intro ω
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp only [Z, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    ring
  -- The mean `p(A)` exceeds the midpoint by at least `γ`.
  have hTV := totalVariationDist_eq_measureReal_sub_measureReal q₀ q₁
  rw [← hA] at hTV
  have hpq := (abs_sub_le_iff.mp
    (MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
      (μ := p) (ν := q₀) hAm)).2
  have hgap : (q₀.real A + q₁.real A) / 2 + γ ≤ p.real A := by linarith
  have hsub : {ω | ({i | Y i ω ∈ A}.ncard : ℝ) / n < (q₀.real A + q₁.real A) / 2} ⊆
      {ω | (1 / n : ℝ) * ∑ i, Z i ω - (1 / n : ℝ) * ∑ i, P[Z i] ≤ -γ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hfrac] at hω
    rw [hsum]
    linarith
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le hZind hZmeas
    hZrange hγ
  have hden : ((1 : ℝ) - 0) ^ 2 = 1 := by norm_num
  rw [hden, div_one] at hH
  exact (measureReal_mono hsub).trans hH

end MathlibExt.Probability.Statistics.RobustScheffeTest

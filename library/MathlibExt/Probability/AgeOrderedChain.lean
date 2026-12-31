/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Age-dependent transitions in a multistate life table

We use row vectors for laws and index a transition by the age at the start of the interval.
The order of the factors in the product matters even for deterministic transitions.
-/

public section

open MeasureTheory Matrix
open scoped ProbabilityTheory

namespace AgeOrderedChain

variable {Ω S : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [Fintype S] [DecidableEq S] {Z : ℕ → Ω → S} {P : ℕ → Matrix S S ℝ} {D : Finset S}

-- Only the two successive ages enter the balance equation, and D may be empty here.
private lemma row_law_and_absorption_of_joint [IsFiniteMeasure μ]
    (hZ : ∀ n i, MeasurableSet (Z n ⁻¹' {i})) (hP : ∀ n, P n ∈ rowStochastic ℝ S)
    (habs : ∀ n, ∀ d ∈ D, P n d d = 1)
    (hjoint : ∀ n i j, μ.real ((Z n ⁻¹' {i}) ∩ (Z (n + 1) ⁻¹' {j})) =
      μ.real (Z n ⁻¹' {i}) * P n i j) :
    let π := fun n i => μ.real (Z n ⁻¹' {i})
    (∀ n, π n = π 0 ᵥ* ((List.range n).map P).prod) ∧ Monotone (fun n => ∑ d ∈ D, π n d) := by
  intro π
  have step (n : ℕ) : π (n + 1) = π n ᵥ* P n := by
    funext j
    -- Partition the event of arrival at j according to the state at departure.
    have h := sum_measureReal_preimage_singleton (μ := μ.restrict (Z (n + 1) ⁻¹' {j}))
      (f := Z n) Finset.univ (fun i _ => hZ n i)
    rw [Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply_univ] at h
    rw [vecMul_apply_eq_sum]
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [measureReal_restrict_apply (hZ n i), hjoint]
  constructor
  · intro n
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih, vecMul_vecMul, List.prod_range_succ]
  · refine monotone_nat_of_le_succ fun n => Finset.sum_le_sum fun d hd => ?_
    rw [step, vecMul_apply_eq_sum]
    calc
      π n d = π n d * P n d d := by rw [habs n d hd, mul_one]
      _ ≤ _ := Finset.single_le_sum (f := fun i => π n i * P n i d)
        (fun i _ => mul_nonneg measureReal_nonneg (nonneg_of_mem_rowStochastic (hP n)))
        (Finset.mem_univ d)

/-- **State distribution in a discrete-time multistate life table.** Let `Z` be a Markov chain
on a finite state space, adapted to a filtration `ℱ` on a probability space with law `μ`.
Given the history through age `n`, the conditional probability of state `j` at age `n + 1`
is the entry in column `j` of the current state's row of the row-stochastic matrix `P n`.
Suppose the nonempty set `D` consists of absorbing death states at every age.

Then the row of state probabilities at age `n` is the initial row multiplied on the right by
$P_0 P_1 \cdots P_{n-1}$ in that order, and the total probability of the death states never
decreases. The matrices need not commute. The life table requires `_hD`, although the same
conclusions hold for the empty set, whose mass is always zero.

Source: the repository page `multistate-life-table-by-matrix-products.md` credits a partial
result to J. Ledent, *An Improved Methodology for Constructing Increment-Decrement Life Tables
from the Transition Perspective*, IIASA Working Paper WP-80-104, 1980,
<http://pure.iiasa.ac.at/id/eprint/1365/1/WP-80-104.pdf> (discussion of equation (4))
(not read; unverified). -/
theorem row_law_and_absorption [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m}
    (hZ : ∀ n i, MeasurableSet[ℱ n] (Z n ⁻¹' {i})) (hP : ∀ n, P n ∈ rowStochastic ℝ S)
    (_hD : D.Nonempty) (habs : ∀ n, ∀ d ∈ D, P n d d = 1)
    (hstep : ∀ n j, μ[(Z (n + 1) ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω => P n (Z n ω) j) :
    let π := fun n i => μ.real (Z n ⁻¹' {i})
    (∀ n, π n = π 0 ᵥ* ((List.range n).map P).prod) ∧ Monotone (fun n => ∑ d ∈ D, π n d) := by
  refine row_law_and_absorption_of_joint (fun n i => ℱ.le n _ (hZ n i)) hP habs ?_
  intro n i j
  -- Integrating over a state event also works when its probability is zero.
  have hj := ℱ.le (n + 1) _ (hZ (n + 1) j)
  rw [← setIntegral_one_eq_measureReal, ← setIntegral_indicator hj,
    ← setIntegral_condExp (ℱ.le n) ((integrable_const (1 : ℝ)).indicator hj) (hZ n i)]
  calc
    _ = ∫ _ in Z n ⁻¹' {i}, P n i j ∂μ := by
      refine setIntegral_congr_ae (ℱ.le n _ (hZ n i)) ?_
      filter_upwards [hstep n j] with ω hω hi
      exact hω.trans (congrArg (fun k => P n k j) hi)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

end AgeOrderedChain

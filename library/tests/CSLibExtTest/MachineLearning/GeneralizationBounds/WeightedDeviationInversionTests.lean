/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.WeightedDeviationInversion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the casewise inversion of a weighted deviation

* The geometric weight with $r = 1$ and $\lambda = 2$ at $t = 3$ is $4 = 2^2$.
* For the Dirac measure at one point, the sample of that point, the class of the constant
  function $1$, $T(f) = f$ at the point, $B = 1$, $r = 1/2$, $K = 2$ and the geometric weight with
  $\lambda = 2$, the deviation is $0$, and the multiplicative case gives $1 \le 2 \cdot 1$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.WeightedDeviationInversionTests

open MeasureTheory MathlibExt.Probability.FiniteProbability
open CSLibExt.MachineLearning.GeneralizationBounds

/-- The geometric weight with $r = 1$ and $\lambda = 2$ at $t = 3$ is $4$: the least $k$ with
$3 \le 2^k$ is $2$. -/
example : geometricWeight 1 2 3 = 4 := by
  have h : sInf {k : ℕ | (3 : ℝ) ≤ 1 * 2 ^ k} = 2 := by
    refine le_antisymm (Nat.sInf_le (by norm_num)) (le_csInf ⟨2, by norm_num⟩ fun k hk ↦ ?_)
    by_contra hlt
    interval_cases k <;> norm_num at hk
  rw [geometricWeight, h]
  norm_num

/-- For the Dirac measure at one point, the sample of that point, the constant function $1$,
$T(f) = f$ at the point, $B = 1$, $r = 1/2$, $K = 2$ and the geometric weight with $\lambda = 2$,
the conclusion of the multiplicative case is $1 \le 2 \cdot 1$. -/
example : (∫ y, (fun _ : Unit ↦ (1 : ℝ)) y ∂(Measure.dirac ())) ≤
    2 / (2 - 1) * sampleMean (fun i : Fin 1 ↦ (fun _ : Unit ↦ (1 : ℝ)) ((fun _ ↦ ()) i)) := by
  have hmean : sampleMean (fun i : Fin 1 ↦ (fun _ : Unit ↦ (1 : ℝ)) ((fun _ ↦ ()) i)) = 1 := by
    simp [sampleMean_eq_sum_div]
  have h := le_of_weighted_deviation_le (Measure.dirac ()) (fun _ : Fin 1 ↦ ())
    (F := {fun _ : Unit ↦ (1 : ℝ)}) (T := fun f ↦ f ()) (B := 1) one_pos
    (fun f hf ↦ by rw [Set.mem_singleton_iff.1 hf]; simp) (r := 1 / 2) (K := 2) (by norm_num)
    (by norm_num) (w := fun f ↦ geometricWeight (1 / 2) 2 (f ())) (η := 2)
    (Or.inr ⟨2, by norm_num, rfl, rfl⟩)
    (fun f hf ↦ by
      rw [Set.mem_singleton_iff.1 hf, hmean]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self,
        mul_zero]
      norm_num)
    _ (Set.mem_singleton _)
  exact h.2 (by norm_num)

end CSLibExtTest.MachineLearning.GeneralizationBounds.WeightedDeviationInversionTests

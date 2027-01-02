/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.AbsorptionFateProbabilities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of the fundamental matrix of an absorbing chain

The chain on `{0, 1}` with `P(0, 0) = P(0, 1) = 1 / 2` and the absorbing state `1`.

* The expected number of visits to `0` before absorption, starting from `0`, is `2`.
* The first absorbing state reached from `0` is `1` with probability `1`.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open WantedExt.Biology.AbsorptionFateProbabilities

namespace DomainsTest.Biology.Bioinformatics.AbsorptionFateProbabilities

/-- The transition probabilities. -/
private noncomputable def P : StochasticMatrix 1 where
  prob := ![![1 / 2, 1 / 2], ![0, 1]]
  nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  row_sum := fun i => by
    fin_cases i
    · change ∑ j : Fin 2, ![(1 / 2 : ℝ), 1 / 2] j = 1
      norm_num [Fin.sum_univ_two]
    · change ∑ j : Fin 2, ![(0 : ℝ), 1] j = 1
      norm_num [Fin.sum_univ_two]

private lemma absorbing : ∀ r ∈ ({1} : Finset (Fin 2)), P.prob r r = 1 := fun r hr => by
  rw [Finset.mem_singleton.1 hr]
  rfl

private lemma eq_zero {x : Fin 2} (hx : x ∉ ({1} : Finset (Fin 2))) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd (Finset.mem_singleton_self _) hx

private lemma reach : ∀ x : Fin (1 + 1), x ∉ ({1} : Finset (Fin (1 + 1))) →
    0 < markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
      {ω | hittingAfter (fun n (ω : ℕ → Fin (1 + 1)) => ω n)
        (({1} : Finset (Fin (1 + 1))) : Set (Fin (1 + 1))) 0 ω < ⊤} := by
  intro x hx
  have h1 : 0 < (markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
      {ω | ω 1 = 1}).toReal := by
    rw [measureReal_eval_one, eq_zero hx]
    norm_num [P]
  refine (ENNReal.toReal_pos_iff.1 h1).1.trans_le (measure_mono fun ω hω => ?_)
  exact (hittingAfter_coord_lt_top_iff _ ω).2 ⟨1, by simpa using hω⟩

/-- The transient state. -/
private def o : {x : Fin (1 + 1) // x ∉ ({1} : Finset (Fin (1 + 1)))} := ⟨0, by decide⟩

private lemma eq_o (i : {x : Fin (1 + 1) // x ∉ ({1} : Finset (Fin (1 + 1)))}) : i = o :=
  Subtype.ext (eq_zero i.2)

/-- The block of the transient state. -/
private noncomputable def Q : Matrix {x : Fin (1 + 1) // x ∉ ({1} : Finset (Fin (1 + 1)))}
    {x : Fin (1 + 1) // x ∉ ({1} : Finset (Fin (1 + 1)))} ℝ := fun i j => P.prob i j

-- The expected number of visits.
example : (∫⁻ ω, ∑' n : ℕ, (if (n : WithTop ℕ) <
    hittingAfter (fun n (ω : ℕ → Fin (1 + 1)) => ω n)
      (({1} : Finset (Fin (1 + 1))) : Set (Fin (1 + 1))) 0 ω ∧ ω n = 0 then 1 else 0)
    ∂markovChainMeasure (finiteChainKernel P) (Measure.dirac 0)).toReal = 2 := by
  obtain ⟨-, h1, -⟩ := absorption_fundamentalMatrix P {1} absorbing reach
  refine (h1 o o).symm.trans ?_
  have h2 : (1 - Q)⁻¹ = Matrix.of fun _ _ => 2 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [eq_o i, eq_o j, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_eq_single o fun k hk => absurd (eq_o k) hk, Matrix.one_apply_eq]
    change 2 - (1 / 2 : ℝ) * 2 = 1
    norm_num
  exact congrFun (congrFun h2 o) o

-- The first absorbing state.
example : (markovChainMeasure (finiteChainKernel P) (Measure.dirac 0)
    {ω | ∃ n : ℕ, hittingAfter (fun n (ω : ℕ → Fin (1 + 1)) => ω n)
      (({1} : Finset (Fin (1 + 1))) : Set (Fin (1 + 1))) 0 ω = n ∧ ω n = 1}).toReal = 1 := by
  obtain ⟨-, -, h1, h2, -⟩ := absorption_fundamentalMatrix P {1} absorbing reach
  refine (h1 o ⟨1, Finset.mem_singleton_self _⟩).symm.trans ?_
  rw [← h2 o]
  exact (Fintype.sum_eq_single _ fun r hr =>
    absurd (Subtype.ext (Finset.mem_singleton.1 r.2)) hr).symm

end DomainsTest.Biology.Bioinformatics.AbsorptionFateProbabilities

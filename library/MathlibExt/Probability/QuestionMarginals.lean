/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import MathlibExt.InformationTheory.GallagerExponent

/-!
# Diagonal dominance of question distributions

The two players receive questions from the same finite set. The joint law is a probability
mass function on ordered pairs, so the question set is necessarily nonempty.
-/

@[expose] public section

namespace PMF

variable {Q : Type*} [Fintype Q]

/-- A joint question law `π` on a finite set is `C`-diagonally dominant if `C > 0` and
for every question `q` the mass of `(q, q)` is at least `C` times the larger of its row
and column sums. These sums include the diagonal. The test includes questions of zero
marginal probability and does not require `π` to be symmetric.

Source: [L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and
RE-completeness of independent set games* (arXiv:2505.05253v2, §2.2)][mancinska2025independentset]
(not read; unverified). -/
def IsDiagonallyDominant (π : PMF (Q × Q)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ q, C * max (∑ r, (π (q, r)).toReal) (∑ r, (π (r, q)).toReal) ≤ (π (q, q)).toReal

/-- For `C > 0`, diagonal dominance of a finite question law is equivalent to bounding `C`
times each marginal separately by the corresponding diagonal entry. It implies that the
total probability of equal questions is at least `C`. Even without dominance, if either
marginal vanishes at a question, its diagonal mass is zero.

Source: derived here. -/
lemma diagonal_dominance_criterion (π : PMF (Q × Q)) {C : ℝ} (hC : 0 < C) :
    (π.IsDiagonallyDominant C ↔ ∀ q,
      C * ((π.map Prod.fst) q).toReal ≤ (π (q, q)).toReal ∧
      C * ((π.map Prod.snd) q).toReal ≤ (π (q, q)).toReal) ∧
    (π.IsDiagonallyDominant C → C ≤ ∑ q, (π (q, q)).toReal) ∧
    ∀ q, ((π.map Prod.fst) q).toReal = 0 ∨ ((π.map Prod.snd) q).toReal = 0 →
      (π (q, q)).toReal = 0 := by
  have tests : π.IsDiagonallyDominant C ↔ ∀ q,
      C * ((π.map Prod.fst) q).toReal ≤ (π (q, q)).toReal ∧
      C * ((π.map Prod.snd) q).toReal ≤ (π (q, q)).toReal := by
    simp only [IsDiagonallyDominant, hC, true_and, mul_max_of_nonneg _ _ hC.le,
      max_le_iff, toReal_map_fst_apply, toReal_map_snd_apply]
  refine ⟨tests, ?_, ?_⟩
  · intro h
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun q _ ↦ (tests.mp h q).1
    rwa [← Finset.mul_sum, MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one,
      mul_one] at hsum
  · intro q h
    apply le_antisymm _ ENNReal.toReal_nonneg
    rcases h with h | h
    · exact (InformationTheory.toReal_le_map_apply π Prod.fst (q, q)).trans_eq h
    · exact (InformationTheory.toReal_le_map_apply π Prod.snd (q, q)).trans_eq h

end PMF

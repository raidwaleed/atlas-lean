/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LikelihoodRatioChernoff
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Tests for the likelihood-ratio Chernoff bound

* `likelihood_ratio_chernoff_bound` applied to the coordinates of the product space
  `Xⁿ` with `n` copies of `p`, the canonical i.i.d. sample.
* Independence cannot be dropped: three copies of one fair coin flip `Y` with `p` the fair coin and
  `q` the point mass at `true` give `P[p(Y)³ ≤ q(Y)³] = 1/2 > BC(p, q)³ = (1/2)^{3/2}`.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance
open MathlibExt.Probability.Statistics.LikelihoodRatioChernoff

namespace MathlibExtTest.Probability.Statistics.LikelihoodRatioChernoff

/-- The bound for the coordinates of `Xⁿ` under the product of `n` copies of `p`. -/
example {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (p q : PMF X) (n : ℕ) :
    (Measure.pi fun _ : Fin n => p.toMeasure).real
        {x | ∏ i, (p (x i)).toReal ≤ ∏ i, (q (x i)).toReal} ≤
      Real.exp (-(n * hellingerDist p.toMeasure q.toMeasure ^ 2)) := by
  have h := likelihood_ratio_chernoff_bound p q (Measure.pi fun _ : Fin n => p.toMeasure)
    (fun i x => x i) (fun i => (measurable_pi_apply i).aemeasurable)
    (iIndepFun_pi (X := fun _ (y : X) => y) fun _ => aemeasurable_id)
    (fun i => (measurePreserving_eval _ i).map_eq)
  exact h.2.1.trans h.2.2

/-- Without independence the bound fails: for the fair coin `p`, the point mass `q` at `true` and
three copies of a single fair coin flip, the event has probability `1/2`, more than
`BC(p, q)³ = (1/2)^{3/2}`. All the other hypotheses hold. -/
example :
    let p : PMF Bool := PMF.ofFintype (fun _ => 2⁻¹)
      (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)
    let q : PMF Bool := PMF.pure true
    let Y : Fin 3 → Bool → Bool := fun _ => id
    (∀ i, AEMeasurable (Y i) p.toMeasure) ∧ (∀ i, p.toMeasure.map (Y i) = p.toMeasure) ∧
      ¬ p.toMeasure.real {ω | ∏ i, (p (Y i ω)).toReal ≤ ∏ i, (q (Y i ω)).toReal} ≤
        (∑' x, √((p x).toReal * (q x).toReal)) ^ 3 := by
  intro p q Y
  refine ⟨fun _ => aemeasurable_id, fun _ => Measure.map_id, ?_⟩
  have hp : ∀ b, (p b).toReal = 1 / 2 := by
    intro b
    simp [p, PMF.ofFintype_apply]
  have hE : {ω | ∏ i, (p (Y i ω)).toReal ≤ ∏ i, (q (Y i ω)).toReal} = {true} := by
    ext ω
    cases ω <;> norm_num [Y, hp, q, PMF.pure_apply]
  have hP : p.toMeasure.real {true} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact hp true
  have hBC : ∑' x, √((p x).toReal * (q x).toReal) = √(1 / 2) := by
    rw [tsum_fintype, Fintype.sum_bool]
    simp [hp, q, PMF.pure_apply]
  rw [hE, hP, hBC]
  have h1 : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have h0 : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hsq : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  nlinarith

end MathlibExtTest.Probability.Statistics.LikelihoodRatioChernoff

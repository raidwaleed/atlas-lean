/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquares

/-! # Affine prediction of a real random variable -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.LinearModel (isMinOn_population_least_squares_iff)

namespace MathlibExt

/-- **Normal equations for the best linear predictor.** Let `X` and `Y` be square-integrable
real random variables on a probability space, with `X` of positive variance. A real intercept
`a` and slope `b` minimize the mean square of `R = Y - a - b * X` among all real pairs if and
only if both `R` and `R * X` have mean zero. Exactly one pair solves these equations. -/
public theorem population_affine_normal_equations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hVar : 0 < variance X P) :
    let R := fun (p : ℝ × ℝ) (ω : Ω) => Y ω - p.1 - p.2 * X ω
    let loss := fun p => ∫ ω, R p ω ^ 2 ∂P
    let normal := fun p => (∫ ω, R p ω ∂P) = 0 ∧ (∫ ω, R p ω * X ω ∂P) = 0
    (∀ p, IsMinOn loss Set.univ p ↔ normal p) ∧ ∃! p, normal p := by
  intro R loss normal
  have equations (a b : ℝ) : normal (a, b) ↔
      b = cov[Y, X; P] / Var[X; P] ∧ a = P[Y] - b * P[X] := by
    have hYa : MemLp (fun ω => Y ω - a) 2 P := hY.sub (memLp_const a)
    have hR : MemLp (R (a, b)) 2 P := hYa.sub (hX.const_mul b)
    have hmean : P[R (a, b)] = P[Y] - a - b * P[X] := by
      dsimp only [R]
      rw [integral_sub (hYa.integrable one_le_two) ((hX.const_mul b).integrable one_le_two),
        integral_sub (hY.integrable one_le_two) (integrable_const a), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    -- Center the mixed moment to remove the intercept.
    have hcross : P[R (a, b) * X] - P[R (a, b)] * P[X] = cov[Y, X; P] - b * Var[X; P] := by
      rw [← covariance_eq_sub hR hX]
      dsimp only [R]
      rw [covariance_fun_sub_left hYa (hX.const_mul b) hX,
        covariance_sub_const_left (hY.integrable one_le_two), covariance_const_mul_left,
        covariance_self hX.aemeasurable]
    have hfirst : P[R (a, b)] = 0 ↔ a = P[Y] - b * P[X] := by
      rw [hmean, sub_right_comm, sub_eq_zero, eq_comm]
    change (P[R (a, b)] = 0 ∧ P[R (a, b) * X] = 0) ↔ _
    rw [← hfirst]
    refine Iff.trans (and_congr_right fun h => ?_) and_comm
    rw [h, zero_mul, sub_zero] at hcross
    rw [hcross, sub_eq_zero, eq_div_iff hVar.ne', eq_comm]
  constructor
  · rintro ⟨a, b⟩
    exact (isMinOn_population_least_squares_iff hY hX hVar a b).trans (equations a b).symm
  · let β := cov[Y, X; P] / Var[X; P]
    refine ⟨(P[Y] - β * P[X], β), (equations _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨a, b⟩ h
    obtain ⟨rfl, rfl⟩ := (equations a b).mp h
    rfl

end MathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.Normed.Operator.ContinuousApproxRightInverse

import MathlibExt.Analysis.FunctionalAnalysis.BartleGraves
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

/-!
# Correcting an approximate continuous right inverse

Iterate the residual of an approximate selection and sum the successive
corrections. Geometric bounds give uniform convergence on bounded
neighbourhoods and make the sum a continuous exact selection. The
residual iteration is the one used in the proof of the open mapping theorem.
-/

public section

open Filter Function
open scoped BigOperators Topology

namespace ContinuousLinearMap

/-- Let `f : E →L[ℝ] F` be a continuous linear map of real normed spaces with `E` complete.
Suppose a continuous map `g : F → E` satisfies `‖g y‖ ≤ C * ‖y‖` for a given `C ≥ 0` and
`‖y - f (g y)‖ ≤ ‖y‖ / 2`. Then `f` admits a continuous right inverse with norm at `y` at most
`2 * C * ‖y‖`. Neither completeness of `F` nor surjectivity of `f` is assumed. -/
theorem exists_continuous_rightInverse_of_approximate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (g : F → E) (hg : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hNorm : ∀ y, ‖g y‖ ≤ C * ‖y‖)
    (hResidual : ∀ y, ‖y - f (g y)‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    ∃ s : F → E, Continuous s ∧ Function.RightInverse s f ∧ ∀ y, ‖s y‖ ≤ 2 * C * ‖y‖ := by
  let residual (y : F) := y - f (g y)
  let term (n : ℕ) (y : F) := g (residual^[n] y)
  let selection (y : F) := ∑' n, term n y
  have hResidualCont : Continuous residual := continuous_id.sub (f.continuous.comp hg)
  have hTermCont (n : ℕ) : Continuous (term n) := hg.comp (hResidualCont.iterate n)
  have hHalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hIter (y : F) (n : ℕ) : ‖residual^[n] y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hResidual _).trans (mul_le_mul_of_nonneg_left ih hHalf)
  have hTerm (n : ℕ) (y : F) : ‖term n y‖ ≤ (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by
    calc
      _ ≤ C * ‖residual^[n] y‖ := hNorm _
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hIter y n) hC
      _ = _ := mul_left_comm _ _ _
  have hSummableNorm (y : F) : Summable (fun n => ‖term n y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hTerm n y)
      (Summable.mul_right _ summable_geometric_two)
  refine ⟨selection, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    have hOn : ContinuousOn selection (Metric.ball y 1) := by
      change ContinuousOn (fun x => ∑' n, term n x) (Metric.ball y 1)
      refine continuousOn_tsum (fun n => (hTermCont n).continuousOn)
        (Summable.mul_right (C * (‖y‖ + 1)) summable_geometric_two) ?_
      intro n x hx
      have hxy := (Metric.mem_ball.1 hx).le
      rw [dist_eq_norm] at hxy
      have hX : ‖x‖ ≤ ‖y‖ + 1 := by
        calc
          ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ 1 + ‖y‖ := add_le_add hxy le_rfl
          _ = ‖y‖ + 1 := add_comm _ _
      exact (hTerm n x).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hX hC) (pow_nonneg hHalf n))
    exact hOn.continuousAt (Metric.ball_mem_nhds y zero_lt_one)
  · intro y
    have hFinite (n : ℕ) : f (∑ i ∈ Finset.range n, term i y) = y - residual^[n] y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, f.map_add, ih, Function.iterate_succ_apply', sub_add]
    have hSum : Tendsto (fun n => f (∑ i ∈ Finset.range n, term i y)) atTop (𝓝 (f (selection y))) :=
      (f.continuous.tendsto _).comp ((hSummableNorm y).of_norm.hasSum.tendsto_sum_nat)
    simp only [hFinite] at hSum
    have hGeo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖y‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hHalf (by norm_num)).mul_const ‖y‖
    have hResidualZero : Tendsto (fun n => residual^[n] y) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (hIter y) hGeo)
    have hLimit : Tendsto (fun n => y - residual^[n] y) atTop (𝓝 y) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hResidualZero
    exact tendsto_nhds_unique hSum hLimit
  · intro y
    calc
      ‖selection y‖ ≤ ∑' n, ‖term n y‖ := norm_tsum_le_tsum_norm (hSummableNorm y)
      _ ≤ ∑' n, (1 / 2 : ℝ) ^ n * (C * ‖y‖) :=
        (hSummableNorm y).tsum_le_tsum (fun n => hTerm n y)
          (Summable.mul_right _ summable_geometric_two)
      _ = 2 * C * ‖y‖ := by rw [tsum_mul_right, tsum_geometric_two, mul_assoc]

/-- Every surjective continuous linear map of real Banach spaces admits a continuous right
inverse with a positive linear growth bound. This is a corollary of
`MathlibExt.Analysis.FunctionalAnalysis.BartleGravesWanted.bartle_graves` for bundled continuous
maps, without the homogeneity conclusion. -/
theorem exists_continuous_bounded_rightInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) (hf : Function.Surjective f) :
    ∃ C > 0, ∃ s : C(F, E), Function.RightInverse s f ∧ ∀ y, ‖s y‖ ≤ C * ‖y‖ := by
  obtain ⟨s, C, hC, hs, heq, _, _, hnorm⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.BartleGravesWanted.bartle_graves f hf
  refine ⟨C + 1, add_pos_of_nonneg_of_pos hC one_pos, ⟨s, hs⟩, heq, ?_⟩
  intro y
  exact (hnorm y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg y))

end ContinuousLinearMap

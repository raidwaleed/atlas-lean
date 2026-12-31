/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Max–min information from experiment counts

`MathlibExt.experiment_max_min_rate_pos` treats a finite array of information values.
`MathlibExt.experiment_max_min_rate_pos_of_llr` applies it to the expected log-likelihood
ratios of the observation laws under competing hypotheses.
-/

open Convexity Finset MeasureTheory

namespace MathlibExt

/-- **Max–min rate for a nonnegative array.** Let `J` be a nonempty finite set of alternatives
and `E` a finite set of experiments. Suppose each row of the nonnegative real array `D` has a
positive entry, so `E` is automatically nonempty. The minimum `g q` of the row sums weighted
by `q` attains a positive maximum `I` on the probability simplex. For all nonnegative real
counts `n`, `g n` is at most `I` times the total count. The entries need not be divergences. -/
public theorem experiment_max_min_rate_pos {E J : Type*} [Fintype E] [Fintype J] [Nonempty J]
    (D : J → E → ℝ) (hD : ∀ j e, 0 ≤ D j e) (hsep : ∀ j, ∃ e, 0 < D j e) :
    let g := fun q : E → ℝ ↦ univ.inf' univ_nonempty fun j ↦ ∑ e, q e * D j e
    ∃ I : ℝ, IsGreatest (g '' {q : E → ℝ | (∀ e, 0 ≤ q e) ∧ ∑ e, q e = 1}) I ∧
      0 < I ∧ ∀ n : E → ℝ, (∀ e, 0 ≤ n e) → g n ≤ I * ∑ e, n e := by
  intro g
  have : Nonempty E := (hsep (Classical.arbitrary J)).nonempty
  have hc : IsCompact {q : E → ℝ | (∀ e, 0 ≤ q e) ∧ ∑ e, q e = 1} := by
    have h := isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ E).continuous
    rw [StdSimplex.range_toFun_comp_weights] at h
    convert h using 1
    ext q
    simp
  have hg : Continuous g := Continuous.finset_inf'_apply _ fun j _ ↦
    continuous_finsetSum _ fun e _ ↦ (continuous_apply e).mul continuous_const
  let u : StdSimplex ℝ E := .barycenter
  have hu : g u.weights ∈ g '' {q : E → ℝ | (∀ e, 0 ≤ q e) ∧ ∑ e, q e = 1} :=
    ⟨_, ⟨u.weights_nonneg, u.total_of_fintype⟩, rfl⟩
  obtain ⟨I, hI⟩ := (hc.image hg).exists_isGreatest ⟨_, hu⟩
  refine ⟨I, hI, lt_of_lt_of_le ?_ (hI.2 hu), ?_⟩
  · refine (lt_inf'_iff _).mpr fun j _ ↦ ?_
    obtain ⟨e, he⟩ := hsep j
    have hpos : 0 < u.weights e := by
      rw [StdSimplex.weights_barycenter_apply]
      positivity
    exact sum_pos' (fun a _ ↦ mul_nonneg (u.weights_nonneg a) (hD j a))
      ⟨e, mem_univ e, mul_pos hpos he⟩
  intro n hn
  rcases (sum_nonneg fun e (_ : e ∈ univ) ↦ hn e).eq_or_lt with h | h
  · have hz (e : E) : n e = 0 :=
      (sum_eq_zero_iff_of_nonneg fun e _ ↦ hn e).mp h.symm e (mem_univ e)
    simp [g, hz]
  have hq : g (StdSimplex.normalizeWeights n) ≤ I :=
    hI.2 ⟨_, ⟨StdSimplex.normalizeWeights_nonneg hn, StdSimplex.sum_normalizeWeights hn⟩, rfl⟩
  obtain ⟨j, hj, hle⟩ := (inf'_le_iff _).mp hq
  refine (inf'_le_iff _).mpr ⟨j, hj, (div_le_iff₀ h).mp ?_⟩
  simpa only [StdSimplex.normalizeWeights_of_pos h, div_mul_eq_mul_div, ← sum_div] using hle

open scoped Classical in
/-- **Max–min information rate for experiment counts.** Consider finitely many experiments and
finitely many hypotheses, at least two. For each experiment the observation laws are mutually
absolutely continuous probability measures on a common space. For each ordered pair of distinct
hypotheses the log-likelihood ratio is square-integrable under the first law in every experiment
and has positive expectation in some experiment. Fix `i`. The minimum over `j ≠ i` of the
weighted divergences from `i` to `j` attains a positive maximum `I` over experiment distributions.
For any nonnegative real counts, this minimum is at most `I` times their sum. Separation implies
that the experiment set is nonempty. No choice of dominating measure or policy is needed. -/
public theorem experiment_max_min_rate_pos_of_llr {Θ E Ω : Type*} [Fintype Θ] [Nontrivial Θ]
    [Fintype E] [MeasurableSpace Ω] (P : Θ → E → Measure Ω) [∀ i e, IsProbabilityMeasure (P i e)]
    (hac : ∀ i j e, P i e ≪ P j e)
    (h₂ : ∀ i j, i ≠ j → ∀ e, MemLp (llr (P i e) (P j e)) 2 (P i e))
    (hsep : ∀ i j, i ≠ j → ∃ e, 0 < ∫ x, llr (P i e) (P j e) x ∂P i e) (i : Θ) :
    have : Nonempty {j // j ≠ i} := nonempty_subtype.mpr (exists_ne i)
    let D := fun (j : {j // j ≠ i}) (e : E) ↦ ∫ x, llr (P i e) (P j e) x ∂P i e
    let g := fun q : E → ℝ ↦ univ.inf' univ_nonempty fun j ↦ ∑ e, q e * D j e
    ∃ I : ℝ, IsGreatest (g '' {q : E → ℝ | (∀ e, 0 ≤ q e) ∧ ∑ e, q e = 1}) I ∧
      0 < I ∧ ∀ n : E → ℝ, (∀ e, 0 ≤ n e) → g n ≤ I * ∑ e, n e := by
  intro hJ D
  refine experiment_max_min_rate_pos D ?_ fun j ↦ hsep i j.val j.property.symm
  intro j e
  simpa [D] using InformationTheory.integral_llr_add_sub_measure_univ_nonneg (hac i j e)
    ((h₂ i j j.property.symm e).integrable (by norm_num))

end MathlibExt

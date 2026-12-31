/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Uniqueness of Padé approximants

The cross-difference has degree at most `m + n`. The two error bounds force even its
lowest nonzero term to have degree at least `m + n + 1`.
-/

open Asymptotics Filter Polynomial
open scoped Topology

namespace MathlibExt

private theorem eq_zero_of_eval_isBigO_pow {p : ℂ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (h : (fun z => p.eval z) =O[𝓝[≠] 0] fun z => z ^ (d + 1)) : p = 0 := by
  by_contra hp
  obtain ⟨u, hpu, hu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  have hk : p.rootMultiplicity 0 < d + 1 := by
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact Nat.lt_succ_of_le (p.natTrailingDegree_le_natDegree.trans hd)
  -- After dividing out the lowest power, the remaining factor tends to zero.
  have ho := h.trans_isLittleO ((isLittleO_pow_pow hk).mono nhdsWithin_le_nhds)
  have hu₀ : Tendsto (fun z => u.eval z) (𝓝[≠] 0) (𝓝 0) := by
    refine ho.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    rw [congrArg (eval z) hpu, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hz')]
  exact hu (dvd_iff_isRoot.mpr (tendsto_nhds_unique
    (u.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hu₀))

/-- **Uniqueness of Padé approximants.** Let `f` be a complex function near zero and `m, n`
nonnegative integers. Suppose `P, R` have degree at most `m`, `Q, S` have degree at most `n`,
and neither denominator vanishes at zero. If both `P/Q - f` and `R/S - f` are `O(z^(m+n+1))`
at zero, then `P*S = R*Q` and the two quotients agree as rational functions. The polynomial
pairs need not agree, and no regularity of `f` is required. -/
public theorem pade_cross_eq_of_error (f : ℂ → ℂ) (m n : ℕ) (P Q R S : ℂ[X])
    (hP : P.natDegree ≤ m) (hR : R.natDegree ≤ m) (hQ : Q.natDegree ≤ n) (hS : S.natDegree ≤ n)
    (hQ₀ : Q.eval 0 ≠ 0) (hS₀ : S.eval 0 ≠ 0)
    (hPQ : (fun z => P.eval z / Q.eval z - f z) =O[𝓝 0] fun z => z ^ (m + n + 1))
    (hRS : (fun z => R.eval z / S.eval z - f z) =O[𝓝 0] fun z => z ^ (m + n + 1)) :
    P * S = R * Q ∧ algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q =
      algebraMap ℂ[X] (RatFunc ℂ) R / algebraMap ℂ[X] (RatFunc ℂ) S := by
  have hcross : P * S = R * Q := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_isBigO_pow (d := m + n)
    · exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hP hS))
        (natDegree_mul_le.trans (Nat.add_le_add hR hQ)))
    have h := (hPQ.sub hRS).mul ((Q * S).continuous.continuousAt.tendsto.isBigO_one ℂ)
    simp only [mul_one] at h
    refine (h.congr' ?_ EventuallyEq.rfl).mono nhdsWithin_le_nhds
    filter_upwards [Q.continuous.continuousAt.eventually_ne hQ₀,
      S.continuous.continuousAt.eventually_ne hS₀] with z hq hs
    rw [sub_sub_sub_cancel_right, div_sub_div _ _ hq hs, eval_mul,
      div_mul_cancel₀ _ (mul_ne_zero hq hs), eval_sub, eval_mul, eval_mul, mul_comm (Q.eval z)]
  have hq : Q ≠ 0 := by rintro rfl; simp at hQ₀
  have hs : S ≠ 0 := by rintro rfl; simp at hS₀
  refine ⟨hcross, (div_eq_div_iff (RatFunc.algebraMap_ne_zero hq)
    (RatFunc.algebraMap_ne_zero hs)).mpr ?_⟩
  rw [← map_mul, ← map_mul, hcross]

end MathlibExt

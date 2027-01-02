/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Newton remainder of the Cauchy kernel

`MathlibExt.cauchy_kernel_newton_remainder` gives the exact remainder and its order of
vanishing, counting repeated nodes separately.
-/

open Finset

namespace MathlibExt

/-- **Exact Newton remainder of the Cauchy kernel.** Use the first `m` terms of `a` as complex
nodes, allowing repetitions, and write `w j u` for the product of `u - a i` over `i < j`.
For complex `t` distinct from `z` and all `m` nodes, `1 / (t - z)` equals the sum of
`w j z / w (j + 1) t` over `j < m` plus `w m z / ((t - z) * w m t)`. When `m = 0` the sum is
empty and the products are one. The point `z` may be a node: the order of the remainder as a
function of its argument at `z` is the number of occurrences of `z` among the nodes. -/
public theorem cauchy_kernel_newton_remainder (m : ℕ) (a : ℕ → ℂ) (t z : ℂ)
    (htz : t ≠ z) (ha : ∀ i < m, t ≠ a i) :
    let w := fun (j : ℕ) (u : ℂ) ↦ ∏ i ∈ range j, (u - a i)
    1 / (t - z) = (∑ j ∈ range m, w j z / w (j + 1) t) + w m z / ((t - z) * w m t) ∧
      analyticOrderAt (fun u ↦ w m u / ((t - u) * w m t)) z =
        ((range m).filter fun i ↦ a i = z).card := by
  intro w
  have hw (j : ℕ) (hj : j ≤ m) : w j t ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (ha i ((mem_range.mp hi).trans_le hj))
  have htz' := sub_ne_zero.mpr htz
  constructor
  · let R := fun j ↦ w j z / ((t - z) * w j t)
    have step (j : ℕ) (hj : j ∈ range m) : w j z / w (j + 1) t = R j - R (j + 1) := by
      have hjt := hw j (mem_range.mp hj).le
      have hja := sub_ne_zero.mpr (ha j (mem_range.mp hj))
      have next (u : ℂ) : w (j + 1) u = w j u * (u - a j) := prod_range_succ _ _
      unfold R
      rw [next, next]
      field_simp
      ring
    rw [sum_congr rfl step, sum_range_sub', sub_add_cancel]
    simp [R, w]
  · -- Factor out precisely the copies of the node at z. The remaining quotient is a unit there.
    have hd : (t - z) * w m t ≠ 0 := mul_ne_zero htz' (hw m le_rfl)
    have han (s : Finset ℕ) :
        AnalyticAt ℂ (fun u ↦ (∏ i ∈ s, (u - a i)) / ((t - u) * w m t)) z := by
      fun_prop (disch := exact hd)
    refine (han (range m)).analyticOrderAt_eq_natCast.mpr
      ⟨_, han ((range m).filter fun i ↦ a i ≠ z), div_ne_zero ?_ hd, ?_⟩
    · exact prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (mem_filter.mp hi).2.symm
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [← prod_filter_mul_prod_filter_not (range m) (fun i ↦ a i = z), smul_eq_mul,
        ← mul_div_assoc, ← prod_const]
      congr 2
      exact prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

end MathlibExt

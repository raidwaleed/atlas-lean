/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Powers in a coset

Moving a subgroup element past a power of the coset representative introduces a conjugate
on the left of the previous product. Reversing `List.range` records this order.
-/

namespace MathlibExt

/-- **Powers in a coset as products of conjugates.** Let `A` be a normal subgroup of a group `G`
and `t : G`. Conjugation `α(a) = t⁻¹ * a * t` is an automorphism of `A`. For every `a : A` and
`n ≥ 1`, the power `(t * a)^n` equals `t^n` times the ordered product of the iterates of `α`
on `a`, from exponent `n - 1` down to `0`. If `t^n = 1`, then `α^n = 1` and `(t * a)^n` equals
that product and belongs to `A`. Neither finiteness nor commutativity is needed.

The positive exponent ensures a final factor `a`. The proof also works at zero, when the
product is empty. -/
public theorem coset_power_descending_conjugates {G : Type*} [Group G] (A : Subgroup G)
    [A.Normal] (t : G) :
    ∃ α : MulAut A, (∀ a : A, (α a : G) = t⁻¹ * (a : G) * t) ∧
      ∀ (a : A) (n : ℕ) (_hn : 1 ≤ n),
        let P := ((List.range n).reverse.map fun j => (α ^ j) a).prod
        (t * (a : G)) ^ n = t ^ n * (P : G) ∧
          (t ^ n = 1 → α ^ n = 1 ∧ (t * (a : G)) ^ n = (P : G) ∧ (t * (a : G)) ^ n ∈ A) := by
  let α : MulAut A := (MulAut.conjNormal t)⁻¹
  have hα (j : ℕ) : α ^ j = (MulAut.conjNormal (t ^ j))⁻¹ := by
    rw [map_pow, ← inv_pow]
  refine ⟨α, MulAut.conjNormal_inv_apply t, ?_⟩
  intro a n _hn P
  have expand (k : ℕ) : (t * (a : G)) ^ k =
      t ^ k * (((List.range k).reverse.map fun j => (α ^ j) a).prod : A) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hr : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
        simp [List.range_succ]
      rw [pow_succ', ih, pow_succ' t, hr, List.map_cons, List.prod_cons, Subgroup.coe_mul,
        hα k, MulAut.conjNormal_inv_apply]
      simp only [mul_assoc, mul_inv_cancel_left]
  refine ⟨expand n, fun ht => ?_⟩
  have hp : (t * (a : G)) ^ n = (P : G) := by rw [expand n, ht, one_mul]
  exact ⟨by rw [hα, ht, map_one, inv_one], hp, hp.symm ▸ P.property⟩

end MathlibExt

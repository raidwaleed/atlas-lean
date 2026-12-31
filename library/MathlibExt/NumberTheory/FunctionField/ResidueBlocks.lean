/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Separation by blocks of powers

Strip off the lowest block of coefficients modulo a power of `X`, then cancel that power
and repeat. No degree bound on the members of the family is needed.
-/

open Polynomial Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {E G : Type*} [Field E] [Fintype G]

private lemma blocks {Q L : ℕ} (W : G → E[X])
    (h : ∀ p : G → E[X], (∀ g, (p g).natDegree ≤ L) → X ^ Q ∣ ∑ g, p g * W g → p = 0)
    {B : ℕ} (p : Fin B → G → E[X]) (hp : ∀ j g, (p j g).natDegree ≤ L)
    (hz : ∑ j : Fin B, (∑ g, p j g * W g) * X ^ (Q * j.val) = 0) : p = 0 := by
  induction B with
  | zero => exact funext fun j => Fin.elim0 j
  | succ B ih =>
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, mul_zero, pow_zero, mul_one, Fin.val_succ, Nat.mul_succ,
      pow_add, ← mul_assoc, ← sum_mul] at hz
    have h0 : p 0 = 0 := by
      refine h (p 0) (hp 0) ?_
      rw [eq_neg_of_add_eq_zero_left hz, dvd_neg]
      exact dvd_mul_left _ _
    rw [h0] at hz
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at hz
    have hs := ih (fun j => p j.succ) (fun j => hp j.succ)
      ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ X_ne_zero))
    funext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hs j

/-- If combinations of the `W g` with coefficients of degree at most `L` are independent
modulo `X^Q`, multiplying by `X^i` for `i<A≤L+1` and `X^(Q*j)` for `j<B` gives a linearly
independent family over the field. -/
public theorem block_independence {Q L A B : ℕ} (W : G → E[X]) (hA : A ≤ L + 1)
    (h : ∀ p : G → E[X], (∀ g, (p g).natDegree ≤ L) → X ^ Q ∣ ∑ g, p g * W g → p = 0)
    (c : Fin B × G × Fin A → E)
    (hz : ∑ i : Fin B × G × Fin A, C (c i) *
      (X ^ i.2.2.val * W i.2.1 * X ^ (Q * i.1.val)) = 0) : c = 0 := by
  let p (j : Fin B) (g : G) := ∑ i : Fin A, C (c (j, g, i)) * X ^ i.val
  have hp (j : Fin B) (g : G) : (p j g).natDegree ≤ L := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have he : ∑ j : Fin B, (∑ g, p j g * W g) * X ^ (Q * j.val) = 0 := by
    simpa only [Fintype.sum_prod_type, p, sum_mul, mul_assoc] using hz
  have ht := blocks W h p hp he
  funext ⟨j, g, i⟩
  have hi : (p j g).coeff i.val = 0 := by rw [ht]; simp
  simpa only [p, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, sum_ite_eq, mem_univ,
    ite_true, Pi.zero_apply] using hi

end MetaMathlibExt.PolynomialCharacter

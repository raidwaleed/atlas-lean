/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
**Clearing denominators on the reciprocal grid.** Substituting $y_i=1/(1-x_i)$
into a polynomial of total degree $d$ and multiplying by $\prod_i(1-x_i)^d$
preserves its sign at $x_i=1-1/n_i$ for positive integers $n_i$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities].
-/

@[expose] public section

namespace ReciprocalGrid

open MvPolynomial

/-- **Reciprocal substitution with denominators cleared.** For $q=\sum_a c_a y^a$
with total degree $d$, return $\sum_a c_a\prod_i(1-x_i)^{d-a_i}$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, proof of Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
noncomputable def clearDenominators {ι R : Type*} [Fintype ι] [CommRing R]
    (q : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ a ∈ q.support, C (q.coeff a) * ∏ i, (1 - X i) ^ (q.totalDegree - a i)

private theorem inv_pow_sub {x : ℚ} (hx : x ≠ 0) {a d : ℕ} (ha : a ≤ d) :
    x⁻¹ ^ (d - a) = x⁻¹ ^ d * x ^ a := by
  conv_rhs => rw [← Nat.sub_add_cancel ha, pow_add]
  rw [mul_assoc, inv_pow x a, inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- **Evaluation on the reciprocal grid.** For positive integers $n_i$, specializing
coefficients by a ring homomorphism $h$ gives
$p(1-1/n_i)=(\prod_i n_i^{-d})q(n_i)$, where $p$ is the cleared polynomial.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, proof of Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
theorem eval_clearDenominators {ι R : Type*} [Fintype ι] [CommRing R]
    (q : MvPolynomial ι R) (h : R →+* ℚ) (n : ι → ℕ+) :
    eval₂Hom h (fun i ↦ 1 - (n i : ℚ)⁻¹) (clearDenominators q) =
      (∏ i, (n i : ℚ)⁻¹ ^ q.totalDegree) * eval₂Hom h (fun i ↦ (n i : ℚ)) q := by
  classical
  rw [clearDenominators, map_sum, coe_eval₂Hom h (fun i ↦ (n i : ℚ)), eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [map_mul, eval₂Hom_C, map_prod, map_pow, map_sub, map_one, eval₂Hom_X', sub_sub_cancel]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ inv_pow_sub (by positivity)
    ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree q i))

/-- **A strict sign test for an integer zero.** If $r$ has integer values after specialization
by $h$, the cleared polynomial for $r^2-1$ is negative at $(1-1/n_i)_i$ exactly when
$r(n_1,\ldots,n_k)=0$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
theorem eval_clear_sq_sub_one_neg_iff {ι R : Type*} [Fintype ι] [CommRing R]
    {r : MvPolynomial ι R} {h : R →+* ℤ} {n : ι → ℕ+} :
    eval₂Hom ((Int.castRingHom ℚ).comp h) (fun i ↦ 1 - (n i : ℚ)⁻¹)
        (clearDenominators (r ^ 2 - 1)) < 0 ↔ eval₂Hom h (fun i ↦ (n i : ℤ)) r = 0 := by
  have hpos : 0 < ∏ i, (n i : ℚ)⁻¹ ^ (r ^ 2 - 1).totalDegree :=
    Finset.prod_pos fun i _ ↦ by positivity
  rw [eval_clearDenominators]
  simp only [mul_neg_iff, hpos, hpos.not_gt, true_and, false_and, or_false]
  have hcast := map_eval₂Hom h (fun i ↦ (n i : ℤ)) (Int.castRingHom ℚ) (r ^ 2 - 1)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hcast
  rw [← hcast, map_sub, map_pow, map_one]
  norm_cast
  constructor
  · intro hlt
    by_contra hn
    have hsq := sq_pos_of_ne_zero hn
    omega
  · intro hz
    simp [hz]

/-- **Nonnegativity and the absence of positive integer zeros.** For $p$ obtained by clearing
$r^2-1$, one has $p(x)\ge0$ throughout $S^k$ if and only if $r(n)\ne0$ for every positive
integer tuple $n$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
theorem nonnegative_iff_no_root {ι : Type*} [Fintype ι] {r : MvPolynomial ι ℤ} :
    (∀ n : ι → ℕ+, 0 ≤ eval₂Hom (Int.castRingHom ℚ) (fun i ↦ 1 - (n i : ℚ)⁻¹)
      (clearDenominators (r ^ 2 - 1))) ↔
      ∀ n : ι → ℕ+, eval₂Hom (RingHom.id ℤ) (fun i ↦ (n i : ℤ)) r ≠ 0 := by
  apply forall_congr'
  intro n
  simpa only [RingHom.comp_id, not_lt] using
    (eval_clear_sq_sub_one_neg_iff (r := r) (h := RingHom.id ℤ) (n := n)).not

attribute [inherit_doc clearDenominators] clearDenominators.eq_1

end ReciprocalGrid

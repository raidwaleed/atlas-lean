/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ReciprocalGrid
import Mathlib.Tactic

/-!
**Six-variable sign checks.** The polynomials $y_1-2$ and $y_1^2+1$ respectively give a negative
grid value and no negative grid value after clearing. Both transformations are tested on codes.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; examples here.
-/

open MvPolynomial

namespace ReciprocalGrid.Tests

private theorem root_degree : (((X 0 - 2 : MvPolynomial (Fin 6) ℤ) ^ 2) - 1).totalDegree = 2 := by
  have hpoly : (X 0 - 2 : MvPolynomial (Fin 6) ℤ) ^ 2 - 1 = X 0 ^ 2 + (C (-4) * X 0 + C 3) := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hpoly, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
  rw [totalDegree_X_pow]
  apply lt_of_le_of_lt (totalDegree_add _ _)
  have hlin := totalDegree_mul (C (-4) : MvPolynomial (Fin 6) ℤ) (X 0)
  simp only [totalDegree_C, totalDegree_X, zero_add] at hlin
  simp only [totalDegree_C, Nat.max_zero]
  omega

/-- **Negative value at a root.** For $r=y_1-2$, the cleared value at $(1/2,0,0,0,0,0)$ is $-1/4$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; example here. -/
public theorem root_value : eval₂Hom (Int.castRingHom ℚ) (fun i : Fin 6 ↦ if i = 0 then 1/2 else 0)
    (clearDenominators ((X 0 - 2) ^ 2 - 1)) = -(1/4) := by
  have he := eval_clearDenominators ((X 0 - 2) ^ 2 - 1) (Int.castRingHom ℚ)
    (fun i : Fin 6 ↦ if i = 0 then 2 else 1)
  rw [root_degree] at he
  norm_num [Fin.prod_univ_succ, apply_ite] at he ⊢
  exact he

/-- **Root sign equivalence.** For $r=y_1-2$, strict negativity occurs exactly when $n_1=2$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; example here. -/
public theorem root_sign {n : Fin 6 → ℕ+} : eval₂Hom (Int.castRingHom ℚ) (fun i ↦ 1 - (n i : ℚ)⁻¹)
    (clearDenominators ((X 0 - 2) ^ 2 - 1)) < 0 ↔ (n 0 : ℕ) = 2 := by
  have he := eval_clear_sq_sub_one_neg_iff (r := X 0 - 2) (h := RingHom.id ℤ) (n := n)
  simp only [RingHom.comp_id] at he
  refine he.trans ?_
  simp only [map_sub, map_ofNat, eval₂Hom_X', sub_eq_zero]
  omega

/-- **No negative value without a root.** For $r=y_1^2+1$, the cleared polynomial is nonnegative
on $S^6$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; example here. -/
public theorem rootless_sign (n : Fin 6 → ℕ+) :
    0 ≤ eval₂Hom (Int.castRingHom ℚ) (fun i ↦ 1 - (n i : ℚ)⁻¹)
      (clearDenominators ((X 0 ^ 2 + 1) ^ 2 - 1)) := by
  apply le_of_not_gt
  intro hn
  have hz := (eval_clear_sq_sub_one_neg_iff (r := X 0 ^ 2 + 1) (h := RingHom.id ℤ) (n := n)).mp hn
  simp only [map_add, map_one, map_pow, eval₂Hom_X'] at hz
  nlinarith [sq_nonneg ((n 0 : ℕ) : ℤ)]

/-- **Value at the origin.** For $r=y_1^2+1$ all six denominators equal one and $r^2-1=3$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; example here. -/
public theorem rootless_value : eval₂Hom (Int.castRingHom ℚ) (fun _ : Fin 6 ↦ 0)
    (clearDenominators ((X 0 ^ 2 + 1) ^ 2 - 1)) = 3 := by
  have he := eval_clearDenominators ((X 0 ^ 2 + 1) ^ 2 - 1) (Int.castRingHom ℚ)
    (fun _ : Fin 6 ↦ 1)
  norm_num at he ⊢
  exact he

-- The executable clearing algorithm on the actual coefficients of the two test polynomials.
example : clearedTerms [([2,0,0,0,0,0],1,0), ([1,0,0,0,0,0],0,4), ([0,0,0,0,0,0],3,0)] =
    [([0,2,2,2,2,2],1,0), ([1,2,2,2,2,2],0,4), ([2,2,2,2,2,2],3,0)] := rfl

example : clearedTerms [([4,0,0,0,0,0],1,0), ([2,0,0,0,0,0],2,0)] =
    [([0,4,4,4,4,4],1,0), ([2,4,4,4,4,4],2,0)] := rfl

end ReciprocalGrid.Tests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlgebraicCurvatureTensor
import Mathlib.Tactic.LinearCombination

/-!
# Pair symmetry from the first Bianchi identity

Over a field of characteristic different from two, a four-linear form skew in each pair
satisfies pair symmetry and the cyclic identity on the first three arguments if it satisfies
the cyclic identity on the last three. On a real inner product space these are the two
remaining conditions in `IsAlgebraicCurvatureTensor`.
-/

namespace CurvatureIdentities

-- The symmetry argument does not use linearity in any of the four slots.
private theorem pair_and_cyclic_of_function {K V : Type*} [CommRing K] [IsLeftCancelMulZero K]
    [NeZero (2 : K)] (T : V → V → V → V → K)
    (hl : ∀ a b c d, T a b c d = -T b a c d)
    (hr : ∀ a b c d, T a b c d = -T a b d c)
    (hcyc : ∀ a b c d, T a b c d + T a c d b + T a d b c = 0) :
    (∀ a b c d, T a b c d = T c d a b) ∧
      ∀ x y z w, T x y z w + T y z x w + T z x y w = 0 := by
  have rev (a b c d : V) : T b a d c = T a b c d := by
    rw [hl, hr a b, neg_neg]
  have pair (a b c d : V) : T a b c d = T c d a b := by
    -- Fix each argument in turn. Reversing both pairs aligns the terms that cancel.
    have hb := hcyc b a d c
    have hc := hcyc c d a b
    have hd := hcyc d c b a
    rw [rev a b c d, rev d b a c] at hb
    rw [rev a c d b, rev b c a d] at hc
    rw [rev c d a b, rev a d b c] at hd
    apply mul_left_cancel₀ (NeZero.ne (2 : K))
    linear_combination hcyc a b c d + hb - hc - hd
  refine ⟨pair, ?_⟩
  intro x y z w
  rw [pair x y z w, pair y z x w, pair z x y w, hl z w, hl x w, hl y w]
  linear_combination -hcyc w x y z

/-- Let `T` be a four-linear form over a field of characteristic different from two.
If `T` is skew in each pair and its cyclic sum in the last three slots vanishes, then
exchanging the pairs preserves `T` and its cyclic sum in the first three slots vanishes.
No inner product is required. These identities are derived here. -/
public theorem pair_and_cyclic {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K)
    (hl : ∀ a b c d, T a b c d = -T b a c d)
    (hr : ∀ a b c d, T a b c d = -T a b d c)
    (hcyc : ∀ a b c d, T a b c d + T a c d b + T a d b c = 0) :
    (∀ a b c d, T a b c d = T c d a b) ∧
      ∀ x y z w, T x y z w + T y z x w + T z x y w = 0 :=
  pair_and_cyclic_of_function (fun a b c d ↦ T a b c d) hl hr hcyc

end CurvatureIdentities

/-- On a real inner product space, a four-linear form skew in both pairs with vanishing
cyclic sum in the last three slots is an algebraic curvature tensor. -/
public theorem IsAlgebraicCurvatureTensor.of_bianchi_last {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hl : ∀ a b c d, T a b c d = -T b a c d)
    (hr : ∀ a b c d, T a b c d = -T a b d c)
    (hcyc : ∀ a b c d, T a b c d + T a c d b + T a d b c = 0) :
    IsAlgebraicCurvatureTensor T := by
  obtain ⟨pair, cyclic⟩ := CurvatureIdentities.pair_and_cyclic T hl hr hcyc
  exact ⟨hl, hr, pair, cyclic⟩

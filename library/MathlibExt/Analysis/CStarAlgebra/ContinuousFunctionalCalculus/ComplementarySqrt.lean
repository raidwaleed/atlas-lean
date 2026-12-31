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

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Square roots of complements of squared contractions

For a self-adjoint contraction `a`, the element `sqrt (1 - a ^ 2)` is a positive contraction
with complementary square. It depends continuously on a norm-continuous family of such
elements. We treat only the complementary coefficient. Source: Bruce Blackadar,
*K-Theory for Operator Algebras*,
2nd ed., Cambridge University Press, 1998, Lemma 19.5.3 (not read; unverified).
-/

public section

namespace CFC

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a unital C-star algebra with a star-compatible partial order, the square of a
self-adjoint contraction is at most one. -/
theorem one_sub_sq_nonneg_of_norm_le_one {a : A} (ha : IsSelfAdjoint a) (hnorm : ‖a‖ ≤ 1) :
    0 ≤ 1 - a ^ 2 := by
  have hsq : 0 ≤ a ^ 2 := by
    simpa only [pow_two, ha.star_eq] using star_mul_self_nonneg a
  rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (a ^ 2) hsq, sq, ha.norm_mul_self,
    sq_le_one_iff₀ (norm_nonneg a)]
  exact hnorm

/-- The positive square root of the complement of a squared self-adjoint contraction
has square `1 - a ^ 2`. -/
theorem sqrt_one_sub_sq_mul_self {a : A} (ha : IsSelfAdjoint a) (hnorm : ‖a‖ ≤ 1) :
    sqrt (1 - a ^ 2) * sqrt (1 - a ^ 2) = 1 - a ^ 2 :=
  sqrt_mul_sqrt_self _ (one_sub_sq_nonneg_of_norm_le_one ha hnorm)

/-- The complementary square root of a self-adjoint contraction is contractive. -/
theorem norm_sqrt_one_sub_sq_le_one {a : A} (ha : IsSelfAdjoint a) (hnorm : ‖a‖ ≤ 1) :
    ‖sqrt (1 - a ^ 2)‖ ≤ 1 := by
  have h : 0 ≤ 1 - a ^ 2 := one_sub_sq_nonneg_of_norm_le_one ha hnorm
  rw [norm_sqrt _ h, Real.sqrt_le_one, CStarAlgebra.norm_le_one_iff_of_nonneg _ h]
  exact sub_le_self _ (by simpa only [pow_two, ha.star_eq] using star_mul_self_nonneg a)

/-- For a continuous family of self-adjoint contractions on a set in a unital C-star algebra
with a star-compatible partial order, the complementary square root is continuous on that set. -/
theorem continuousOn_sqrt_one_sub_sq {X : Type*} [TopologicalSpace X] {s : Set X} {u : X → A}
    (hu : ContinuousOn u s) (hself : ∀ x ∈ s, IsSelfAdjoint (u x))
    (hnorm : ∀ x ∈ s, ‖u x‖ ≤ 1) :
    ContinuousOn (fun x ↦ sqrt (1 - u x ^ 2)) s :=
  continuousOn_sqrt.comp (continuousOn_const.sub (hu.pow 2)) fun x hx ↦
    one_sub_sq_nonneg_of_norm_le_one (hself x hx) (hnorm x hx)

end CFC

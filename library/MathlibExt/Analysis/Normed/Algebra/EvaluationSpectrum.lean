/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Valuation.Basic

/-!
# Kernels of points of the Berkovich spectrum

View the spectrum as a set of real evaluation functions. A point gives a valuation into
nonnegative reals, whose support is the required prime ideal.
-/

open scoped NNReal

namespace EvaluationSpectrum

/-- The bounded multiplicative seminorms on a normed commutative `k`-algebra `A` that
extend the norm on the normed field `k`. Their real values are nonnegative, bounded by
the norm on `A`, normalized at zero and one, and satisfy the ultrametric inequality.
For a non-Archimedean Banach algebra these are the points of its Berkovich spectrum. -/
@[expose] public def points (k A : Type*) [NormedField k] [NormedCommRing A] [NormedAlgebra k A] :
    Set (A → ℝ) :=
  {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x, 0 ≤ v x ∧ v x ≤ ‖x‖) ∧
    (∀ x y, v (x + y) ≤ max (v x) (v y) ∧ v (x * y) = v x * v y) ∧
    ∀ c : k, v (algebraMap k A c) = ‖c‖}

variable {k A : Type*} [NormedField k] [NormedCommRing A] [NormedAlgebra k A]

/-- For a normed commutative algebra over a normed field, every bounded multiplicative
ultrametric seminorm in `points` has a prime ideal as its zero set. -/
public theorem exists_prime_kernel (v : points k A) :
    ∃ P : Ideal A, P.IsPrime ∧ ∀ x, x ∈ P ↔ v.val x = 0 := by
  obtain ⟨h0, h1, hb, hm, _⟩ := v.property
  let w : Valuation A ℝ≥0 :=
    { toFun := fun x ↦ ⟨v.val x, (hb x).1⟩
      map_zero' := NNReal.eq h0
      map_one' := NNReal.eq h1
      map_mul' := fun x y ↦ NNReal.eq (hm x y).2
      map_add_le_max' := fun x y ↦ (hm x y).1 }
  exact ⟨w.supp, inferInstance, fun x ↦ (w.mem_supp_iff x).trans NNReal.coe_eq_zero.symm⟩

/-- Let `k` be a complete non-Archimedean normed field, and `A` a nonzero commutative
non-Archimedean Banach `k`-algebra with `‖1‖ = 1`. Each point of the Berkovich spectrum
of `A` has a prime ideal as its kernel, consisting exactly of the elements it sends to zero.
The ambient Banach and nontriviality assumptions specify this setting; primality already
follows from the point axioms. -/
public theorem exists_prime_kernel_of_banach [_hk : CompleteSpace k] [_uk : IsUltrametricDist k]
    [_hA : CompleteSpace A] [_uA : IsUltrametricDist A] [_hne : Nontrivial A] [_h1 : NormOneClass A]
    (v : points k A) : ∃ P : Ideal A, P.IsPrime ∧ ∀ x, x ∈ P ↔ v.val x = 0 :=
  exists_prime_kernel v

end EvaluationSpectrum

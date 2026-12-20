/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ClusterAlgebra.RankTwoPositivity

/-!
# Tests for positive elements in rank two
-/

namespace MathlibExtTest.RingTheory.ClusterAlgebra.RankTwoPositivity

open MathlibExt.RingTheory.ClusterAlgebra
open MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted

variable (b c : ℕ+)

example : rankTwoVariable b c 1 = initialCluster (Fin 2) 0 := rfl
example : rankTwoVariable b c 2 = initialCluster (Fin 2) 1 := rfl

-- The first steps away from the initial pair use different exponents.
example : rankTwoVariable b c 0 =
    (rankTwoVariable b c 1 ^ (b : ℕ) + 1) / rankTwoVariable b c 2 := rfl

example : rankTwoVariable b c 3 =
    (rankTwoVariable b c 2 ^ (c : ℕ) + 1) / rankTwoVariable b c 1 := rfl

example : rankTwoVariable b c (-1) =
    (rankTwoVariable b c 0 ^ (c : ℕ) + 1) / rankTwoVariable b c 1 := rfl

-- Both directions land in the initial Laurent ring.
example : rankTwoClusterAlgebra b c ≤ laurentSubalgebra (Fin 2) := by
  apply Algebra.adjoin_le
  rintro _ ⟨m, rfl⟩
  change rankTwoVariable b c m ∈ laurentSubalgebra (Fin 2)
  simp only [rankTwoVariable]
  split
  · exact rankTwoSeq_mem_laurentSubalgebra b.pos c.pos _
  · have h (i : Fin 2) : initialCluster (Fin 2) i ∈ laurentSubalgebra (Fin 2) ∧
        (initialCluster (Fin 2) i)⁻¹ ∈ laurentSubalgebra (Fin 2) :=
      ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
    exact rankTwoSeq_mem c.pos b.pos (h 1).1 (h 0).1 (h 1).2 (h 0).2 _

example : ¬ IsPositiveRankTwoElement (0 : rankTwoClusterAlgebra b c) := fun h => h.1 rfl

-- Any negative coefficient, even in a cluster to the left of the initial one, rules out
-- positivity. The exponents themselves need not be nonnegative.
example (f : rankTwoClusterAlgebra b c) (a : ℤ × ℤ →₀ ℤ)
    (ha : a.sum (fun ij n => n • (rankTwoVariable b c (-1) ^ ij.1 *
      rankTwoVariable b c 0 ^ ij.2)) = f.val) (hneg : a (-2, 3) < 0) :
    ¬ IsPositiveRankTwoElement f := by
  intro hf
  obtain ⟨d, -, hd, hnonneg⟩ := hf.2 (-1)
  rw [hd a ha] at hneg
  exact hneg.not_ge (hnonneg _ _)

end MathlibExtTest.RingTheory.ClusterAlgebra.RankTwoPositivity

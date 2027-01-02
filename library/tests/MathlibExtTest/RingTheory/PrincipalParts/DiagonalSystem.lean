/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PrincipalParts.DiagonalSystem

/-!
# Tests for the two actions on principal parts

Check which factor acts on the input of the jet and truncate through order one to order zero.
-/

open scoped TensorProduct TensorProduct.BaseChange
open PrincipalParts

namespace MathlibExtTest.RingTheory.PrincipalParts

variable (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

example (n : ℕ) (z : PrincipalParts A B M n) (b : B) :
    (b ⊗ₜ[A] (1 : B)) • z = b • z :=
  IsScalarTower.algebraMap_smul (B ⊗[A] B) b z

example (n : ℕ) (b : B) (x : M) :
    ((1 : B) ⊗ₜ[A] b) • jet A B M n x = jet A B M n (b • x) := by
  let N : Submodule (B ⊗[A] B) (B ⊗[A] M) := KaehlerDifferential.ideal A B ^ (n + 1) • ⊤
  change ((1 : B) ⊗ₜ[A] b) • N.mkQ ((1 : B) ⊗ₜ[A] x) = N.mkQ ((1 : B) ⊗ₜ[A] (b • x))
  rw [← map_smul, TensorProduct.BaseChange.tmul_smul_tmul, one_mul]

example (b : B) (x : M) :
    truncate A B M (show 0 ≤ 1 by decide)
        (truncate A B M (show 1 ≤ 3 by decide) (b • jet A B M 3 x)) = b • jet A B M 0 x := by
  obtain ⟨hsmul, hjet, _, hcomp⟩ := jet_truncation_system A B M
  rw [← LinearMap.comp_apply, hcomp, (hsmul _ _ _).1, hjet]

example (b : B) : truncate A B B (le_refl 0) (jet A B B 0 b) = jet A B B 0 b := by
  rw [(jet_truncation_system A B B).2.2.1]
  rfl

end MathlibExtTest.RingTheory.PrincipalParts

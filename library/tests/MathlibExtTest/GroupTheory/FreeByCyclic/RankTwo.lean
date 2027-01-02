/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeByCyclic.RankTwo
import MathlibExtTest.GroupTheory.FreeGroup.Automorphism.RadialBasis

/-!
# Tests for free-by-cyclic groups with a fibre of rank two

Two elements of `F₂ ⋊ ℤ` that are not conjugate stay so in some finite quotient. The examples use
the automorphism `x₀ ↦ x₀ x₁`, `x₁ ↦ x₀`, which acts on `ℤ²` by a hyperbolic matrix, and the shear
`x₀ ↦ x₀`, `x₁ ↦ x₁ x₀`, whose action on `ℤ²` fixes a nonzero vector.
-/

namespace MathlibExtTest.GroupTheory.FreeByCyclic.RankTwo

open _root_.FreeGroup (of lift)
open MathlibExtTest.GroupTheory.FreeGroup.Automorphism.RadialBasis (fib)

example {x y : FreeGroup (Fin 2) ⋊[zpowersHom _ fib] Multiplicative ℤ} (h : ¬ IsConj x y) :
    ∃ N : Subgroup (FreeGroup (Fin 2) ⋊[zpowersHom _ fib] Multiplicative ℤ),
      N.Normal ∧ N.FiniteIndex ∧ ∀ g, g * x * g⁻¹ * y⁻¹ ∉ N := by
  by_contra! hn
  exact h (FreeGroup.isConjugacySeparable_semidirectProduct_fin_two fib x y hn)

/- The automorphism that fixes `x₀` and sends `x₁` to `x₁ x₀`. -/
private def shear : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0, of 1 * of 0]) (lift ![of 0, of 1 * (of 0)⁻¹])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

example {x y : FreeGroup (Fin 2) ⋊[zpowersHom _ shear] Multiplicative ℤ} (h : ¬ IsConj x y) :
    ∃ N : Subgroup (FreeGroup (Fin 2) ⋊[zpowersHom _ shear] Multiplicative ℤ),
      N.Normal ∧ N.FiniteIndex ∧ ∀ g, g * x * g⁻¹ * y⁻¹ ∉ N := by
  by_contra! hn
  exact h (FreeGroup.isConjugacySeparable_semidirectProduct_fin_two shear x y hn)

end MathlibExtTest.GroupTheory.FreeByCyclic.RankTwo

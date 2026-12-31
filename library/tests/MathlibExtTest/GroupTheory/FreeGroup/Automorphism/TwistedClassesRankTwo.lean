/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.Automorphism.TwistedClassesRankTwo
import MathlibExtTest.GroupTheory.FreeGroup.Automorphism.RadialBasis

/-!
# Tests for twisted classes of automorphisms of F₂ without nonzero periodic vectors on ℤ²

The automorphism that sends `a` to `a * b` and `b` to `a` has no nontrivial periodic vectors on the
abelianization. So its twisted conjugacy classes are closed in the profinite topology, and its
mapping torus is conjugacy separable.
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.Automorphism.TwistedClassesRankTwo

open MathlibExtTest.GroupTheory.FreeGroup.Automorphism.RadialBasis (fib fib_aperiodic)

example {x y : FreeGroup (Fin 2)} (h : ∀ N : Subgroup (FreeGroup (Fin 2)), N.Normal →
    N.FiniteIndex → ∃ w, w * x * (fib w)⁻¹ * y⁻¹ ∈ N) : ∃ w, w * x * (fib w)⁻¹ = y :=
  FreeGroup.exists_twisted_eq_of_fin_two fib fib_aperiodic h

example : MathlibExt.GroupTheory.KourovkaNotebookShared.IsConjugacySeparable
    (FreeGroup (Fin 2) ⋊[zpowersHom (MulAut (FreeGroup (Fin 2))) fib] Multiplicative ℤ) :=
  FreeGroup.isConjugacySeparable_semidirectProduct_of_fin_two_hyperbolic fib fib_aperiodic

end MathlibExtTest.GroupTheory.FreeGroup.Automorphism.TwistedClassesRankTwo

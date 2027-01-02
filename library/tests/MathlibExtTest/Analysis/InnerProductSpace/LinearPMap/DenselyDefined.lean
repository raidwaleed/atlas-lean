/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.LinearPMap.DenselyDefined
import MathlibExt.LinearAlgebra.LinearPMap.NaturalComposition
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Checks for densely defined operators between Hilbert spaces
-/

open MathlibExt.Analysis.InnerProductSpace
open scoped InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.LinearPMap.DenselyDefined

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

-- A dense subspace and a linear map on it are all the data of a densely defined operator.
example (D : Submodule ℂ H) (hD : Dense (D : Set H)) (f : D →ₗ[ℂ] K) :
    DenselyDefinedOperator H K := ⟨⟨D, f⟩, hD⟩

example (S T : DenselyDefinedOperator H K) (h : S.toLinearPMap = T.toLinearPMap) : S = T := by
  cases S; cases T; congr

-- The graph written out.
example (T : DenselyDefinedOperator H K) (p : H × K) :
    p ∈ T.graph ↔ ∃ x : T.domain, ((x : H), T.toLinearPMap x) = p :=
  LinearPMap.mem_graph_iff' _

-- An operator is closed exactly when its graph is closed for the norm of the Hilbert sum `H ⊕ K`.
example (T : DenselyDefinedOperator H K) :
    T.IsClosed ↔ IsClosed {p : WithLp 2 (H × K) | p.ofLp ∈ T.graph} :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H K).toHomeomorph.isClosed_preimage
    (s := (T.graph : Set (H × K)))).symm

-- Density makes the vector `z` in the definition of the adjoint unique.
example [CompleteSpace H] (T : DenselyDefinedOperator H K) {y : K} {z z' : H}
    (h : ∀ x : T.domain, ⟪T.toLinearPMap x, y⟫_ℂ = ⟪(x : H), z⟫_ℂ)
    (h' : ∀ x : T.domain, ⟪T.toLinearPMap x, y⟫_ℂ = ⟪(x : H), z'⟫_ℂ) : z = z' := by
  have hy : y ∈ T.adjoint.domain := T.mem_adjoint_domain_iff.2 ⟨z, h⟩
  exact ((T.adjoint_apply_eq_iff (y := ⟨y, hy⟩)).2 h).symm.trans (T.adjoint_apply_eq_iff.2 h')

-- For a bounded operator on all of `H` the adjoint is the usual one, defined on all of `K`.
example [CompleteSpace H] [CompleteSpace K] (A : H →L[ℂ] K) :
    (⟨A.toPMap ⊤, dense_univ⟩ : DenselyDefinedOperator H K).adjoint = A.adjoint.toPMap ⊤ :=
  A.toPMap_adjoint_eq_adjoint_toPMap_of_dense dense_univ

-- Self-adjoint means: the same domain as the adjoint, and the same values there.
example [CompleteSpace H] (A : DenselyDefinedOperator H H) :
    IsSelfAdjoint A.toLinearPMap ↔ A.adjoint.domain = A.domain ∧
      ∀ ⦃x : H⦄ ⦃h : x ∈ A.adjoint.domain⦄ ⦃h' : x ∈ A.domain⦄,
        A.adjoint ⟨x, h⟩ = A.toLinearPMap ⟨x, h'⟩ :=
  LinearPMap.isSelfAdjoint_def.trans LinearPMap.ext_iff

-- The identity of a proper dense subspace has the same values as its adjoint, but a smaller domain,
-- so it is not self-adjoint.
example [CompleteSpace H] (D : Submodule ℂ H) (hD : Dense (D : Set H)) (hne : D ≠ ⊤) :
    ¬ IsSelfAdjoint (⟨(ContinuousLinearMap.id ℂ H).toPMap D, hD⟩ :
      DenselyDefinedOperator H H).toLinearPMap := by
  intro h
  have h1 := (ContinuousLinearMap.id ℂ H).toPMap_adjoint_eq_adjoint_toPMap_of_dense hD
  exact hne (congrArg LinearPMap.domain ((LinearPMap.isSelfAdjoint_def.1 h).symm.trans h1))

-- The domain of a composition.
example (A : DenselyDefinedOperator K L) (B : DenselyDefinedOperator H K) (x : H) :
    x ∈ (A.naturalComp (rho := RingHom.id ℂ) B.toLinearPMap).domain ↔
      ∃ hx : x ∈ B.domain, B.toLinearPMap ⟨x, hx⟩ ∈ A.domain :=
  LinearPMap.mem_domain_naturalComp _ _ _

-- The domain of an adjoint need not be dense.
example : ∃ T : DenselyDefinedOperator (lp (fun _ : ℕ ↦ ℂ) 2) ℂ,
    ¬ Dense (T.adjoint.domain : Set ℂ) := by
  obtain ⟨T, hT⟩ := DenselyDefinedOperator.exists_adjoint_domain_eq_bot
  refine ⟨T, fun h ↦ one_ne_zero (α := ℂ) ?_⟩
  simpa [hT] using h.closure_eq.ge (Set.mem_univ 1)

end MathlibExtTest.Analysis.InnerProductSpace.LinearPMap.DenselyDefined

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.Basis
public import Mathlib.Data.Nat.Pairing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Hilbert tensor absorption

A Hilbert space with a basis indexed by the natural numbers is isometrically
isomorphic to its completed tensor square by pairing the two basis indices.
An infinite-dimensional Hilbert space is also isometrically isomorphic to
its completed tensor product with the scalar space of square-summable sequences.
-/

@[expose] public section

noncomputable section

open UniformSpace
open scoped TensorProduct

namespace HilbertBasis

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private def reindexBasis {ι κ : Type*} (b : HilbertBasis ι 𝕜 H) (e : κ ≃ ι) :
    HilbertBasis κ 𝕜 H :=
  HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    rw [e.surjective.range_comp, b.dense_span])

private theorem reindexBasis_apply {ι κ : Type*} (b : HilbertBasis ι 𝕜 H) (e : κ ≃ ι)
    (k : κ) : reindexBasis b e k = b (e k) := by
  unfold reindexBasis
  rw [HilbertBasis.coe_mk]
  rfl

/-- If a complete inner product space has a Hilbert basis indexed by the natural
numbers, its completed Hilbert tensor square is linearly isometric to the
original space by pairing the two basis indices using `Nat.pair`. -/
@[no_expose]
def tensorSquareEquiv (b : HilbertBasis ℕ 𝕜 H) : Completion (H ⊗[𝕜] H) ≃ₗᵢ[𝕜] H :=
  (b.completedTensorProduct b).repr.trans (reindexBasis b Nat.pairEquiv).repr.symm

/-- For a complete inner product space with a Hilbert basis indexed by the natural
numbers, the tensor-square isometry sends the completed pure tensor of basis
vectors `i` and `j` to the basis vector at `Nat.pair i j`. -/
theorem tensorSquareEquiv_basis (b : HilbertBasis ℕ 𝕜 H) (i j : ℕ) :
    b.tensorSquareEquiv ((b i ⊗ₜ[𝕜] b j : H ⊗[𝕜] H) : Completion (H ⊗[𝕜] H)) =
      b (Nat.pair i j) := by
  change (reindexBasis b Nat.pairEquiv).repr.symm ((b.completedTensorProduct b).repr _) = _
  rw [← completedTensorProduct_apply b b i j, (b.completedTensorProduct b).repr_self,
    (reindexBasis b Nat.pairEquiv).repr_symm_single]
  exact reindexBasis_apply b Nat.pairEquiv (i, j)

omit [CompleteSpace H] in
private theorem infinite_of_not_finiteDimensional {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (hH : ¬ FiniteDimensional 𝕜 H) : Infinite ι := by
  by_contra h
  let : Finite ι := not_infinite_iff_finite.mp h
  let : Fintype ι := Fintype.ofFinite ι
  exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

private theorem nonempty_prod_nat_equiv (ι : Type*) [Infinite ι] : Nonempty (ι × ℕ ≃ ι) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ι) (Cardinal.aleph0_le_mk ι)
    Cardinal.aleph0_ne_zero

/-- An infinite-dimensional complete inner product space is linearly
isometric to its completed Hilbert tensor product with the space of
square-summable scalar sequences. The isometry chooses a Hilbert basis of the
space and an equivalence between its index type times the naturals and the
index type itself. -/
@[no_expose]
def infiniteHilbertTensorLpEquiv (hH : ¬ FiniteDimensional 𝕜 H) :
    Completion (H ⊗[𝕜] lp (fun _ : ℕ => 𝕜) 2) ≃ₗᵢ[𝕜] H := by
  classical
  let hBasis := exists_hilbertBasis (𝕜 := 𝕜) (E := H)
  let ι : Set H := Classical.choose hBasis
  let b : HilbertBasis ι 𝕜 H := Classical.choose (Classical.choose_spec hBasis)
  letI := infinite_of_not_finiteDimensional b hH
  let e := (nonempty_prod_nat_equiv ι).some
  let c : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ => 𝕜) 2) := default
  exact (b.completedTensorProduct c).repr.trans (reindexBasis b e).repr.symm

end HilbertBasis

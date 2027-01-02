/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.GeometricModule
public import MathlibExt.LinearAlgebra.BoundedMatrix.HyperplaneCut
public import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap
/-!
# Matrices of bounded maps

A bounded map of a geometric module has a bounded matrix, and a bounded matrix defines a bounded map
with an adjoint.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N}

-- The matrix of a bounded map.
@[nolint docBlame]
noncomputable def BHom.mat (f : BHom A A) : Matrix A.ι A.ι ℤ :=
  A.basis.toMatrix fun k => f (A.basis k)

-- The matrix of a bounded map between two modules is bounded.
theorem BHom.isBoundedMatrix_rect (f : BHom A B) : IsBoundedMatrix B.pos A.pos fun i k =>
    B.basis.repr (f (A.basis k)) i := by
  obtain ⟨d, hd⟩ := f.bdd
  exact ⟨d, fun i k h => by rw [dist_comm]; exact hd k i h⟩

-- The matrix of a bounded map is bounded.
theorem BHom.isBoundedMatrix_mat (f : BHom A A) : IsBoundedMatrix A.pos A.pos f.mat :=
  f.isBoundedMatrix_rect

-- The value of a map on a vector, through the matrix.
theorem BHom.repr_apply (f : BHom A B) (x : M) (i : B.ι) :
    B.basis.repr (f x) i = ∑ᶠ k, B.basis.repr (f (A.basis k)) i * A.basis.repr x k := by
  classical
  conv_lhs => rw [← A.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  rw [finsum_eq_sum_of_support_subset _ (s := (A.basis.repr x).support) fun k hk => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  · rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h => hk (by rw [h, mul_zero])

-- The matrix of a composition is the product of the matrices.
theorem BHom.mat_comp (f g : BHom A A) : (f.comp g).mat = bmul f.mat g.mat := by
  ext i m
  change A.basis.repr (f (g (A.basis m))) i = _
  rw [f.repr_apply]
  rfl

-- The matrix of the identity is the identity matrix.
theorem BHom.mat_id [DecidableEq A.ι] : (BHom.id A).mat = 1 := A.basis.toMatrix_self

-- Two bounded maps with the same matrix are equal.
theorem BHom.ext_mat {f g : BHom A A} (h : f.mat = g.mat) : f = g :=
  BHom.ext fun x => by
    refine A.basis.ext_elem fun i => ?_
    rw [f.repr_apply, g.repr_apply]
    exact finsum_congr fun k => by
      rw [show A.basis.repr (f (A.basis k)) i = A.basis.repr (g (A.basis k)) i from
      congrFun (congrFun h i) k]

-- The linear map of a bounded matrix.
@[nolint docBlame]
noncomputable def matLin (A : Geo X M) (B : Geo X N) {U : Matrix B.ι A.ι ℤ}
    (hU : IsBoundedMatrix B.pos A.pos U) : M →ₗ[ℤ] N :=
  A.basis.constr ℤ fun k => B.basis.repr.symm (Finsupp.ofSupportFinite (fun i => U i k)
    (hU.finite_col B.lf k))

-- The coefficients of the images of the basis vectors under the map of a matrix.
theorem repr_matLin_basis {U : Matrix B.ι A.ι ℤ} (hU : IsBoundedMatrix B.pos A.pos U)
    (k : A.ι) (i : B.ι) :
    B.basis.repr (matLin A B hU (A.basis k)) i = U i k := by
  rw [matLin, Basis.constr_basis, LinearEquiv.apply_symm_apply]
  rfl

-- The transpose of a bounded matrix is bounded.
theorem isBoundedMatrix_transpose {ι κ : Type*} {p : ι → X} {q : κ → X} {U : Matrix ι κ ℤ}
    (hU : IsBoundedMatrix p q U) :
    IsBoundedMatrix q p U.transpose := by
  obtain ⟨d, hd⟩ := hU
  exact ⟨d, fun i k h => by rw [dist_comm]; exact hd k i h⟩

-- The bounded map of a bounded matrix.
@[nolint docBlame]
noncomputable def BHom.ofMat (A : Geo X M) (B : Geo X N) {U : Matrix B.ι A.ι ℤ}
    (hU : IsBoundedMatrix B.pos A.pos U) : BHom A B where
  toFun := matLin A B hU
  adj := matLin B A (isBoundedMatrix_transpose hU)
  bdd := by
    have key := repr_matLin_basis hU
    obtain ⟨d, hd⟩ := hU
    exact ⟨d, fun k i h => by
      rw [key] at h
      rw [dist_comm]
      exact hd i k h⟩
  bdd_adj := by
    have key := repr_matLin_basis (isBoundedMatrix_transpose hU)
    obtain ⟨d, hd⟩ := isBoundedMatrix_transpose hU
    exact ⟨d, fun k i h => by
      rw [key] at h
      rw [dist_comm]
      exact hd i k h⟩
  adjoint x y := by
    have h : (B.dot.compl₁₂ (matLin A B hU) LinearMap.id) = A.dot.compl₁₂ LinearMap.id
        (matLin B A (isBoundedMatrix_transpose hU)) :=
      A.basis.ext fun k => B.basis.ext fun m => by
        simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, Geo.dot_basis_left]
        rw [Geo.dot_basis_right, repr_matLin_basis, repr_matLin_basis]
        rfl
    exact congrArg (fun F : M →ₗ[ℤ] N →ₗ[ℤ] ℤ => F x y) h

-- The matrix of the map of a matrix is this matrix.
theorem BHom.mat_ofMat {U : Matrix A.ι A.ι ℤ} (hU : IsBoundedMatrix A.pos A.pos U) :
    (BHom.ofMat A A hU).mat = U := by
  ext i k
  exact repr_matLin_basis hU k i

end MathlibExt.Topology.Annulus.Internal

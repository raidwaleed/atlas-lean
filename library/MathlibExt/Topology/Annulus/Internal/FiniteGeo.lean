/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.GeometricModule
import Mathlib.Algebra.BigOperators.Fin
/-!
# Geometric modules with finite bases

Every linear map between geometric modules with finite bases is bounded and has an adjoint.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N}

-- Every linear map between modules with finite bases is bounded.
theorem isBdd_of_finite [Finite A.ι] [Finite B.ι] (f : M →ₗ[ℤ] N) : IsBdd A B f := by
  classical
  have := Fintype.ofFinite A.ι
  have := Fintype.ofFinite B.ι
  refine ⟨∑ i : A.ι, ∑ k : B.ι, dist (A.pos i) (B.pos k), fun i k _ => ?_⟩
  refine (Finset.single_le_sum (f := fun k => dist (A.pos i) (B.pos k)) (fun k _ => dist_nonneg)
    (Finset.mem_univ k)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ k : B.ι, dist (A.pos i) (B.pos k))
    (fun i _ => Finset.sum_nonneg fun k _ => dist_nonneg) (Finset.mem_univ i)

-- The adjoint of a linear map between modules with finite bases.
@[nolint docBlame]
noncomputable def finAdj [Finite A.ι] (B : Geo X N) (f : M →ₗ[ℤ] N) : N →ₗ[ℤ] M :=
  letI := Fintype.ofFinite A.ι
  ∑ i : A.ι, (B.dot (f (A.basis i))).smulRight (A.basis i)

private theorem finAdj_apply [Fintype A.ι] (f : M →ₗ[ℤ] N) (y : N) :
    finAdj (A := A) B f y = ∑ i : A.ι, B.dot (f (A.basis i)) y • A.basis i := by
  classical
  unfold finAdj
  have h : (Fintype.ofFinite A.ι) = ‹Fintype A.ι› := Subsingleton.elim _ _
  rw [h]
  simp [LinearMap.sum_apply]

-- The adjoint of a linear map for the scalar product.
theorem dot_finAdj [Finite A.ι] (f : M →ₗ[ℤ] N) (x : M) (y : N) :
    B.dot (f x) y = A.dot x (finAdj (A := A) B f y) := by
  have := Fintype.ofFinite A.ι
  rw [finAdj_apply]
  conv_lhs => rw [← A.basis.sum_repr x]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Geo.dot_basis_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

-- A linear map between geometric modules with finite bases, with its adjoint.
@[nolint docBlame]
noncomputable def BHom.ofLin [Finite A.ι] [Finite B.ι] (f : M →ₗ[ℤ] N) : BHom A B where
  toFun := f
  adj := finAdj (A := A) B f
  bdd := isBdd_of_finite f
  bdd_adj := isBdd_of_finite _
  adjoint x y := dot_finAdj (A := A) (B := B) f x y

-- The value of the bounded map of a linear map.
@[simp] theorem BHom.ofLin_apply [Finite A.ι] [Finite B.ι] (f : M →ₗ[ℤ] N) (x : M) :
    BHom.ofLin (A := A) (B := B) f x = f x :=
  rfl

-- The matrix unit that sends the basis element `j` to the basis element `l` and the other ones to
-- zero.
@[nolint docBlame]
noncomputable def Geo.unit (B : Geo X N) (j l : B.ι) : N →ₗ[ℤ] N := (B.basis.coord j).smulRight
    (B.basis l)

private theorem Geo.unit_apply (B : Geo X N) (j l : B.ι) (x : N) : B.unit j l x = B.basis.repr x j •
    B.basis l := rfl

-- The coefficients of the image under a matrix unit.
theorem Geo.repr_unit (B : Geo X N) [DecidableEq B.ι] (j l : B.ι) (x : N) (k : B.ι) :
    B.basis.repr (B.unit j l x) k = if k = l then B.basis.repr x j else 0 := by
  rw [Geo.unit_apply, map_zsmul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

-- The adjoint of a unit map.
theorem BHom.star_ofLin_unit [Finite B.ι] (j l : B.ι) (y : N) :
    (BHom.ofLin (A := B) (B := B) (B.unit j l)).star y = B.unit l j y := by
  classical
  have := Fintype.ofFinite B.ι
  change finAdj (A := B) B (B.unit j l) y = _
  rw [finAdj_apply, Finset.sum_eq_single j]
  · rw [Geo.unit_apply, Basis.repr_self, Finsupp.single_eq_same, one_smul, Geo.dot_basis_left,
      Geo.unit_apply]
  · intro i _ hi
    rw [Geo.unit_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right hi, zero_smul,
      LinearMap.map_zero, LinearMap.zero_apply, zero_smul]
  · simp

end MathlibExt.Topology.Annulus.Internal

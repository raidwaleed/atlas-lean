/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.AssembledBases
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.ProductMap
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Order.Preorder.Finite

/-!
# Volumes in the exterior annihilator

Let `R` be a commutative ring and `M` an `R`-module with a basis indexed by `Fin m`. The
top coefficient identifies the exterior annihilator with `R`. Multiplication on the left
by complementary monomials isolates the other coefficients. Every linear automorphism
of `M` acts on the annihilator by its ordinary determinant.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

open ExteriorAlgebra Finset
open MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
open MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ}
variable (b : Module.Basis (Fin m) R M)

private lemma monomial_mul_zero (x : determinantModule R M) (s : Finset (Fin m)) (hs : s ≠ ∅) :
    b.ExteriorAlgebra s * x.val = 0 := by
  have kill := ann_left x
  have aux (k : ℕ) (v : Fin (k + 1) → M) : ιMulti R (k + 1) v * x.val = 0 := by
    induction k with
    | zero => simp [ιMulti_apply, kill]
    | succ k ih => rw [ιMulti_succ_apply, mul_assoc, ih, mul_zero]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs))
  rw [basis_apply_ofCard b hk]
  exact aux k _

private lemma mul_coord_ne (s t : Finset (Fin m)) (ht : t ≠ s) :
    b.ExteriorAlgebra.coord univ (b.ExteriorAlgebra sᶜ * b.ExteriorAlgebra t) = 0 := by
  let u := Set.powersetCard.ofCard (rfl : sᶜ.card = sᶜ.card)
  let v := Set.powersetCard.ofCard (rfl : t.card = t.card)
  change b.ExteriorAlgebra.coord univ (b.ExteriorAlgebra u.val * b.ExteriorAlgebra v.val) = 0
  by_cases h : Disjoint u.val v.val
  · have hn : sᶜ ∪ t ≠ univ := by
      intro he
      apply ht
      ext i
      have hi : i ∈ sᶜ ∪ t := he.symm ▸ mem_univ i
      have hd : i ∈ sᶜ → i ∉ t := fun hi => Finset.disjoint_left.mp h hi
      simp only [mem_union, mem_compl] at hi hd
      grind
    rw [basis_mul_of_disjoint b u v h, Set.powersetCard.coe_disjUnion,
      disjUnion_eq_union, map_zsmul_unit]
    simp [u, v, Set.powersetCard.ofCard, Ne.symm hn]
  · rw [basis_mul_of_not_disjoint b u v h, map_zero]

private lemma coord_zero (x : determinantModule R M) (s : Finset (Fin m)) (hs : s ≠ univ) :
    b.ExteriorAlgebra.repr x.val s = 0 := by
  let c := b.ExteriorAlgebra.coord univ
  have hc : sᶜ ≠ ∅ := fun h => hs (by simpa using congrArg (fun t : Finset (Fin m) => tᶜ) h)
  have hx := congrArg c (monomial_mul_zero b x sᶜ hc)
  rw [← b.ExteriorAlgebra.sum_repr x.val, mul_sum, map_sum, map_zero, Fintype.sum_eq_single s] at hx
  · let u := Set.powersetCard.ofCard (rfl : sᶜ.card = sᶜ.card)
    let v := Set.powersetCard.ofCard (rfl : s.card = s.card)
    have h : Disjoint u.val v.val := disjoint_compl_left
    rw [mul_smul_comm, map_smul] at hx
    change _ • c (b.ExteriorAlgebra u.val * b.ExteriorAlgebra v.val) = 0 at hx
    rw [basis_mul_of_disjoint b u v h,
      Set.powersetCard.coe_disjUnion, disjUnion_eq_union, map_zsmul_unit] at hx
    have hu : u.val ∪ v.val = univ := by
      change sᶜ ∪ s = univ
      ext i
      simp only [mem_union, mem_compl, mem_univ, iff_true]
      exact em' _
    rw [hu, smul_comm, smul_eq_zero_iff_eq] at hx
    simpa [c] using hx
  · intro t ht
    rw [mul_smul_comm, map_smul, mul_coord_ne b s t ht, smul_zero]

/-- Let `R` be a commutative ring and `M` an `R`-module with a basis indexed by `Fin m`. The top
exterior coordinate identifies the exterior annihilator of `M` with `R`. -/
def volumeEquiv : determinantModule R M ≃ₗ[R] R := by
  have hv := exteriorBasis_univ b
  exact {
    __ := basisCoordinate R b
    invFun r := r • basisTop b
    left_inv x := by
      apply Subtype.ext
      change b.ExteriorAlgebra.coord univ x.val • ιMulti R m b = x.val
      rw [← hv]
      exact (Fintype.sum_eq_single univ (f := fun s =>
        b.ExteriorAlgebra.repr x.val s • b.ExteriorAlgebra s)
          fun s hs => by rw [coord_zero b x s hs, zero_smul]).symm.trans
            (b.ExteriorAlgebra.sum_repr x.val)
    right_inv r := by
      change b.ExteriorAlgebra.coord univ (r • ιMulti R m b) = r
      simp [← hv] }

/-- Given a basis indexed by `Fin m` over a commutative ring, the inverse volume coordinate
sends one to the ordered wedge of the entire basis. -/
@[simp] lemma volumeEquiv_symm_one :
    ((volumeEquiv b).symm 1).val = ιMulti R m b := by
  change (1 : R) • ιMulti R m b = _
  rw [one_smul]

include b in
/-- If a module over a commutative ring has a basis indexed by `Fin m`, each linear automorphism
acts on its exterior annihilator by multiplication by its ordinary determinant. -/
lemma determinantEquiv_apply_of_basis (e : M ≃ₗ[R] M) (x : determinantModule R M) :
    determinantEquiv e x = LinearMap.det e.toLinearMap • x := by
  let f := (b.ExteriorAlgebra.coord univ).compAlternatingMap (ιMulti R m)
  have hf : f = b.det := by
    have h : f b = 1 := basisCoordinate_basisWedge b (basisTop b).property
    rw [AlternatingMap.eq_smul_basis_det b f, h, one_smul]
  have h : determinantEquiv e ((volumeEquiv b).symm 1) =
      LinearMap.det e.toLinearMap • (volumeEquiv b).symm 1 := by
    apply (volumeEquiv b).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    change b.ExteriorAlgebra.coord univ (ExteriorAlgebra.map e.toLinearMap
      ((volumeEquiv b).symm 1).val) = _
    rw [volumeEquiv_symm_one, map_apply_ιMulti]
    change f (e.toLinearMap ∘ b) = _
    rw [hf, b.det_comp, b.det_self, mul_one]
  obtain ⟨r, rfl⟩ := (volumeEquiv b).symm.surjective x
  rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, h, smul_comm]

end MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

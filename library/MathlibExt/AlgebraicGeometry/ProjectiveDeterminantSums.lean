/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FreeDeterminantVolumes
import MathlibExt.AlgebraicGeometry.BoundedScalarTermSources.Exterior
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Localization

/-!
# Exterior annihilators of products

Over a commutative ring, the ordered wedge comparison for two finite projective modules
is an isomorphism. After localization at any maximal ideal, it takes the tensor of the
volume generators of two finite bases to the volume generator of the concatenated basis.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

open TensorProduct ExteriorAlgebra
open MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- For two modules over a commutative ring, the ordered product wedge intertwines the actions
of linear automorphisms on pure tensors with the action of their product. -/
lemma determinantEquiv_prod (e : M ≃ₗ[R] M) (f : N ≃ₗ[R] N)
    (x : determinantModule R M) (y : determinantModule R N) :
    determinantEquiv (e.prodCongr f) (productMap (x ⊗ₜ[R] y)) =
      productMap (determinantEquiv e x ⊗ₜ[R] determinantEquiv f y) := by
  apply Subtype.ext
  change ExteriorAlgebra.map (e.prodCongr f).toLinearMap (productMap (x ⊗ₜ[R] y)).val = _
  simp only [productMap, LinearMap.codRestrict_apply, productMapAux, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    Submodule.subtype_apply, map_mul]
  have hl : (e.prodCongr f).toLinearMap ∘ₗ LinearMap.inl R M N =
      LinearMap.inl R M N ∘ₗ e.toLinearMap := by ext x <;> simp
  have hr : (e.prodCongr f).toLinearMap ∘ₗ LinearMap.inr R M N =
      LinearMap.inr R M N ∘ₗ f.toLinearMap := by ext x <;> simp
  rw [← AlgHom.comp_apply, map_comp_map, hl, ← map_comp_map, AlgHom.comp_apply,
    ← AlgHom.comp_apply (ExteriorAlgebra.map (e.prodCongr f).toLinearMap), map_comp_map,
    hr, ← map_comp_map, AlgHom.comp_apply]
  rfl

private lemma productMap_basis {m n : ℕ} (b : Module.Basis (Fin m) R M)
    (c : Module.Basis (Fin n) R N) :
    productMap ((volumeEquiv b).symm 1 ⊗ₜ[R] (volumeEquiv c).symm 1) =
      (volumeEquiv ((b.prod c).reindex finSumFinEquiv)).symm 1 := by
  apply Subtype.ext
  simp only [productMap, LinearMap.codRestrict_apply, productMapAux, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    Submodule.subtype_apply, volumeEquiv_symm_one]
  exact (append_wedge (M := ModuleCat.of R M) (N := ModuleCat.of R N) b c).symm

local notation "μ" => (productMap (R := R) (M := M) (N := N))

private lemma productMap_free [Nontrivial R] [Module.Free R M] [Module.Free R N]
    [Module.Finite R M] [Module.Finite R N] : Function.Bijective μ := by
  let b := Module.finBasis R M
  let c := Module.finBasis R N
  let e := TensorProduct.congr (volumeEquiv b).symm (volumeEquiv c).symm
  let f := TensorProduct.lid R R ≪≫ₗ (volumeEquiv ((b.prod c).reindex finSumFinEquiv)).symm
  have h : productMap.comp e.toLinearMap = f.toLinearMap := by
    apply TensorProduct.ext'
    intro r s
    change productMap ((volumeEquiv b).symm r ⊗ₜ[R] (volumeEquiv c).symm s) =
      (volumeEquiv ((b.prod c).reindex finSumFinEquiv)).symm (r * s)
    rw [← mul_one r, ← mul_one s, ← smul_eq_mul, ← smul_eq_mul s, map_smul, map_smul,
      ← smul_tmul', tmul_smul, map_smul, map_smul, productMap_basis]
    simp [← map_smul]
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp
    (show Function.Bijective (productMap.comp e.toLinearMap) from h ▸ f.bijective)

section BaseChange

variable (S : Type) [CommRing S] [Algebra R S]

private lemma one_tmul_algebraMap (r : R) : (1 : S) ⊗ₜ[R] algebraMap R (ExteriorAlgebra R M) r =
    algebraMap S (S ⊗[R] ExteriorAlgebra R M) (algebraMap R S r) := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

private lemma one_tmul_mul (a b : ExteriorAlgebra R M) :
    (1 : S) ⊗ₜ[R] (a * b) = (1 ⊗ₜ[R] a) * (1 ⊗ₜ[R] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma base_inclusion (f : M →ₗ[R] N) {P : Type} [AddCommGroup P] [Module S P]
    (g : S ⊗[R] N →ₗ[S] P) (j : S ⊗[R] M →ₗ[S] P)
    (h : ∀ x, g (1 ⊗ₜ[R] f x) = j (1 ⊗ₜ[R] x)) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map g (baseChangeEquiv R N S (1 ⊗ₜ[R] ExteriorAlgebra.map f x)) =
      ExteriorAlgebra.map j (baseChangeEquiv R M S (1 ⊗ₜ[R] x)) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, one_tmul_algebraMap, one_tmul_algebraMap,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes,
      AlgHom.commutes]
  | ι m => rw [map_apply_ι, baseChangeEquiv_apply, baseChangeEquiv_apply,
      map_apply_ι, map_apply_ι, h]
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul, one_tmul_mul, hx, hy]

variable [Module.Finite R M] [Module.Finite R N] [Module.Projective R M] [Module.Projective R N]

private lemma productMap_base [Nontrivial S] [Module.Free S (S ⊗[R] M)]
    [Module.Free S (S ⊗[R] N)] : Function.Bijective ((μ).baseChange S) := by
  let p := prodRight R S S M N
  let u := AlgebraTensorModule.distribBaseChange R S (determinantModule R M)
    (determinantModule R N) ≪≫ₗ TensorProduct.congr
      (determinantBaseChangeEquiv (M := M) S) (determinantBaseChangeEquiv (M := N) S)
  let v := determinantBaseChangeEquiv (M := M × N) S ≪≫ₗ determinantEquiv p
  let w := productMap (R := S) (M := S ⊗[R] M) (N := S ⊗[R] N)
  have eq : v.toLinearMap.comp ((μ).baseChange S) = w.comp u.toLinearMap := by
    apply AlgebraTensorModule.ext
    intro s z
    rw [← mul_one s, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    congr 1
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => rw [tmul_add, map_add, map_add, h, h']
    | tmul x y =>
      apply Subtype.ext
      simp only [u, v, w, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
        LinearMap.baseChange_tmul]
      change ExteriorAlgebra.map p.toLinearMap
        (determinantBaseChangeEquiv S (1 ⊗ₜ[R] productMap (x ⊗ₜ[R] y))).val = _
      simp only [determinantBaseChangeEquiv_val, LinearMap.baseChange_tmul,
        Submodule.subtype_apply, productMap, LinearMap.codRestrict_apply, productMapAux,
        LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply]
      rw [← one_mul (1 : S), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul,
        one_mul]
      congr 1
      · exact base_inclusion S _ _ _ (fun m => by simp [p]) _
      · exact base_inclusion S _ _ _ (fun n => by simp [p]) _
  apply (Function.Bijective.of_comp_iff' v.bijective _).mp
  change Function.Bijective (v.toLinearMap.comp ((μ).baseChange S))
  rw [eq]
  exact (show Function.Bijective w from productMap_free).comp u.bijective

end BaseChange

variable (R M N) [Module.Finite R M] [Module.Finite R N]
  [Module.Projective R M] [Module.Projective R N]

/-- For two finite projective modules over a commutative ring, wedging the factors in order
identifies the tensor product of their determinants with the determinant of their product. -/
def wedgeEquiv : determinantModule R M ⊗[R] determinantModule R N ≃ₗ[R]
    determinantModule R (M × N) :=
  LinearEquiv.ofBijective productMap (by
    apply bijective_of_localized_maximal
    intro P hP
    let S := Localization.AtPrime P
    have : Module.Free S (S ⊗[R] M) := Module.free_of_flat_of_isLocalRing
    have : Module.Free S (S ⊗[R] N) := Module.free_of_flat_of_isLocalRing
    let f := TensorProduct.mk R S (determinantModule R M ⊗[R] determinantModule R N) 1
    let g := TensorProduct.mk R S (determinantModule R (M × N)) 1
    rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective f g]
    have eq : IsLocalizedModule.map P.primeCompl f g μ =
        ((μ).baseChange S).restrictScalars R := by
      apply IsLocalizedModule.linearMap_ext P.primeCompl f g
      rw [IsLocalizedModule.map_comp]
      ext x
      rfl
    rw [eq]
    exact productMap_base S)

/-- For two finite projective modules over a commutative ring, the wedge equivalence acts on
every tensor by the canonical ordered product map. -/
lemma wedgeEquiv_apply (z : determinantModule R M ⊗[R] determinantModule R N) :
    wedgeEquiv R M N z = productMap z := by rfl

end MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

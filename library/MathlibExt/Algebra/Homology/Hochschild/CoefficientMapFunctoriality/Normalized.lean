/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality.Raw
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Identity and composition of normalized Hochschild maps

The maps induced from the symmetric coefficient bar use its native normalization
and the original tensor coordinates. The identity, composition and witness
independence laws retain the original coefficient maps and their actions.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial TensorProduct MonoidalCategory
universe u v₁ v₂ v₃ z w₁ w₂ w₃

namespace ModuleCat.Algebra.Hochschild.Symmetric

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {M : Type (max u v₁ z)} [AddCommGroup M]
  [Module k M]
  [Module A M]
  [IsScalarTower k A M]

attribute [local instance] Module.oppositeOfCommutingAction
    Module.oppositeOfCommutingAction_smulComm
attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

local instance coefficientBarIdentityOppositeTower {R : Type*} {S : Type*} {X : Type*}
    [Semiring S] [AddCommMonoid X] [Module S X] [SMulCommClass S S X]
    [SMul R S] [SMul R X] [IsScalarTower R S X] :
    IsScalarTower R Sᵐᵒᵖ X := by
  constructor
  intro r a m
  change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
  exact smul_assoc r (MulOpposite.unop a) m

/-- Let k be a commutative ring, A a commutative unital k-algebra,
and M an A-module whose action is compatible with its k-module
structure, regarded as a symmetric bimodule.
The map of the normalized Hochschild complex induced by id_A and
id_M is the identity of N_*(A,M), the quotient of the coefficient
simplicial bar by its degenerate simplices. -/
theorem normalizedCoefficientMap_id :
    normalizedCoefficientMap.{u, v₁, v₁, max u v₁ z}
      (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M) (by intro a m; simp only [LinearMap.id_apply,
          AlgHom.id_apply]) =
        𝟙 (normalizedChainComplex k A M) := by
  let X := coefficientBar k A M
  let e : AlgebraicTopology.NormalizedQuotient.obj X ≅ normalizedChainComplex k A M :=
    ModuleCat.Algebra.Hochschild.normalizationIso k A M
  let b : X ⟶ X := coefficientBarMap.{u, v₁, v₁, max u v₁ z}
    (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
    (by intro a m; simp only [LinearMap.id_apply, AlgHom.id_apply])
  have hb : b = 𝟙 X := coefficientBarMap_id
  have hq : AlgebraicTopology.NormalizedQuotient.map b = 𝟙 _ := by
    rw [hb]
    exact AlgebraicTopology.NormalizedQuotient.map_id X
  change e.inv ≫ AlgebraicTopology.NormalizedQuotient.map b ≫ e.hom = _
  rw [hq]
  simp only [Category.id_comp, Iso.inv_hom_id]

end

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {M N : Type (max u v₁ v₂ z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N]
  [Module A M]
  [IsScalarTower k A M]
  [Module B N]
  [IsScalarTower k B N]

attribute [local instance] Module.oppositeOfCommutingAction
    Module.oppositeOfCommutingAction_smulComm
attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

local instance coefficientMapWitnessOppositeTower {R : Type*} {S : Type*} {X : Type*}
    [Semiring S] [AddCommMonoid X] [Module S X] [SMulCommClass S S X]
    [SMul R S] [SMul R X] [IsScalarTower R S X] :
    IsScalarTower R Sᵐᵒᵖ X := by
  constructor
  intro r a m
  change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
  exact smul_assoc r (MulOpposite.unop a) m

/-- Let k be a commutative ring, A,B commutative unital k-algebras,
and M,N compatible modules over A,B in a common carrier category.
Let g : A → B be a unital k-algebra homomorphism and f : M → N
k-linear with f(am) = g(a)f(m) for every a ∈ A and m ∈ M.
The induced normalized Hochschild chain map is unchanged by the
choice of witness for f(am) = g(a)f(m). -/
theorem normalizedCoefficientMap_witness_independent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf hg : ∀ a m, f (a • m) = g a • f m) :
    normalizedCoefficientMap.{u, v₁, v₂, max u v₁ v₂ z} g f hf =
      normalizedCoefficientMap.{u, v₁, v₂, max u v₁ v₂ z} g f hg := by
  cases Subsingleton.elim hf hg
  rfl

end

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {C : Type v₃} [CommRing C] [Algebra k C]
  {M N P : Type (max u v₁ v₂ v₃ z)} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]
  [Module A M]
  [IsScalarTower k A M]
  [Module B N]
  [IsScalarTower k B N]
  [Module C P]
  [IsScalarTower k C P]

attribute [local instance] Module.oppositeOfCommutingAction
    Module.oppositeOfCommutingAction_smulComm
attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

local instance coefficientMapCompositionOppositeTower {R : Type*} {S : Type*} {X : Type*}
    [Semiring S] [AddCommMonoid X] [Module S X] [SMulCommClass S S X]
    [SMul R S] [SMul R X] [IsScalarTower R S X] :
    IsScalarTower R Sᵐᵒᵖ X := by
  constructor
  intro r a m
  change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
  exact smul_assoc r (MulOpposite.unop a) m

/-- Let k be a commutative ring, A,B,C commutative unital k-algebras,
and M,N,P compatible modules over A,B,C in a common carrier category.
Let g : A → B and h : B → C be unital k-algebra maps, and let
f : M → N and f′ : N → P be k-linear with
f(am) = g(a)f(m) and f′(bn) = h(b)f′(n).
On the normalized coefficient complexes, the maps satisfy
N(h,f′) N(g,f) = N(h ∘ g, f′ ∘ f). -/
theorem normalizedCoefficientMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    normalizedCoefficientMap.{u, v₁, v₂, max u v₁ v₂ v₃ z} g f hf ≫
      normalizedCoefficientMap.{u, v₂, v₃, max u v₁ v₂ v₃ z} h f' hf' =
    normalizedCoefficientMap.{u, v₁, v₃, max u v₁ v₂ v₃ z} (h.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  let X := coefficientBar k A M
  let Y := coefficientBar k B N
  let Z := coefficientBar k C P
  let eA : AlgebraicTopology.NormalizedQuotient.obj X ≅ normalizedChainComplex k A M :=
    ModuleCat.Algebra.Hochschild.normalizationIso k A M
  let eB : AlgebraicTopology.NormalizedQuotient.obj Y ≅ normalizedChainComplex k B N :=
    ModuleCat.Algebra.Hochschild.normalizationIso k B N
  let eC : AlgebraicTopology.NormalizedQuotient.obj Z ≅ normalizedChainComplex k C P :=
    ModuleCat.Algebra.Hochschild.normalizationIso k C P
  let b₁ : X ⟶ Y := coefficientBarMap.{u, v₁, v₂, max u v₁ v₂ v₃ z} g f hf
  let b₂ : Y ⟶ Z := coefficientBarMap.{u, v₂, v₃, max u v₁ v₂ v₃ z} h f' hf'
  let b₃ : X ⟶ Z := coefficientBarMap.{u, v₁, v₃, max u v₁ v₂ v₃ z} (h.comp g) (f'.comp f)
    (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m)))
  have hb : b₁ ≫ b₂ = b₃ := coefficientBarMap_comp g h f f' hf hf'
  let q₁ := AlgebraicTopology.NormalizedQuotient.map b₁
  let q₂ := AlgebraicTopology.NormalizedQuotient.map b₂
  let q₃ := AlgebraicTopology.NormalizedQuotient.map b₃
  have hq : q₁ ≫ q₂ = q₃ :=
    (AlgebraicTopology.NormalizedQuotient.map_comp b₁ b₂).symm.trans
      (congrArg (fun b : X ⟶ Z => AlgebraicTopology.NormalizedQuotient.map b) hb)
  change (eA.inv ≫ q₁ ≫ eB.hom) ≫ (eB.inv ≫ q₂ ≫ eC.hom) = eA.inv ≫ q₃ ≫ eC.hom
  calc
    _ = eA.inv ≫ (q₁ ≫ q₂) ≫ eC.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [hq]

end

end ModuleCat.Algebra.Hochschild.Symmetric

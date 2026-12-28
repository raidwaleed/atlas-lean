/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality.Raw
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricCoefficients
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricDiagonal
public import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
public import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
public import MathlibExt.AlgebraicTopology.SimplicialObject.HomOfComponents
public import MathlibExt.Algebra.Homology.TensorHomFunctoriality

/-!
# Naturality of symmetric bar maps and shuffle pairings

Let k be a commutative ring, A,B commutative k-algebras, and M,N compatible symmetric
coefficients. A unital k-algebra map g : A → B and a k-linear coefficient map f : M → N
satisfying f(a·m) = g(a)·f(m) induce a simplicial map of coefficient bars. The face identities
use the action compatibility; the degeneracy identities use g(1)=1. The coefficient modules and
lifted regular modules are placed in a common universe containing the separate source and target
algebra universes.

The bar map gives a Hochschild chain map with components f ⊗ g^{⊗n}. It commutes with raw bar
coordinates and with normalization. Naturality of the degreewise tensor diagonal and the
Eilenberg–Zilber shuffle map gives naturality of the symmetric shuffle pairing on tensor product
chain complexes. Postcomposing the pairing with target normalization gives the corresponding
normalized-target square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite
open scoped TensorProduct Simplicial MonoidalCategory

universe u v v' z

namespace ModuleCat.Algebra.Hochschild.Symmetric

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M N : Type (max u v v' z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- Let k be a commutative ring, A,B commutative k-algebras and M,N compatible coefficient modules
with symmetric right actions. Place the coefficients in a common universe T = max(u,v,v′,z),
where k,A,B lie in u,v,v′. Let g : A →ₐ[k] B be unital and f : M →ₗ[k] N. Assume f(a·m) =
g(a)·f(m). The simplicial coefficient bar map induces a map on the quotients by degeneracies.
Transporting through the normalized tensor coordinate isomorphisms defines
normalizedCoefficientMap : C̄(A,M) → C̄(B,N). -/
def normalizedCoefficientMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    normalizedChainComplex k A M ⟶ normalizedChainComplex k B N := by
  let := Module.oppositeOfCommutingAction A M
  let := Module.oppositeOfCommutingAction_smulComm A M (R := A)
  let := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  let : IsScalarTower k Aᵐᵒᵖ M := by
    constructor
    intro r a m
    change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact smul_assoc r (MulOpposite.unop a) m
  let := Module.oppositeOfCommutingAction B N
  let := Module.oppositeOfCommutingAction_smulComm B N (R := B)
  let := Module.oppositeOfCommutingAction_smulComm B N (R := k)
  let : IsScalarTower k Bᵐᵒᵖ N := by
    constructor
    intro r a m
    change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact smul_assoc r (MulOpposite.unop a) m
  exact (ModuleCat.Algebra.Hochschild.normalizationIso k A M).inv ≫
    AlgebraicTopology.NormalizedQuotient.map (coefficientBarMap.{u, v, v', z} g f hf) ≫
      (ModuleCat.Algebra.Hochschild.normalizationIso k B N).hom

/-- Let k be a commutative ring, A,B commutative k-algebras and M,N compatible coefficient modules
with symmetric right actions. Place the coefficients in a common universe T = max(u,v,v′,z),
where k,A,B lie in u,v,v′. Let g : A →ₐ[k] B be unital and f : M →ₗ[k] N. Assume f(a·m) =
g(a)·f(m). If π_A,π_B are the normalization projections, F = coefficientChainMap and F̄ =
normalizedCoefficientMap, then π_A ≫ F̄ = F ≫ π_B as chain maps. -/
@[reassoc]
theorem normalizationProjection_coefficientMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    normalizationProjection.{u, v, max u v v' z} k A M ≫ normalizedCoefficientMap.{u, v, v', z} g f
        hf =
      coefficientChainMap.{u, v, v', z} g f hf ≫ normalizationProjection.{u, v', max u v v' z} k B N
          := by
  let := Module.oppositeOfCommutingAction A M
  let := Module.oppositeOfCommutingAction_smulComm A M (R := A)
  let := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  let : IsScalarTower k Aᵐᵒᵖ M := by
    constructor
    intro r a m
    change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact smul_assoc r (MulOpposite.unop a) m
  let := Module.oppositeOfCommutingAction B N
  let := Module.oppositeOfCommutingAction_smulComm B N (R := B)
  let := Module.oppositeOfCommutingAction_smulComm B N (R := k)
  let : IsScalarTower k Bᵐᵒᵖ N := by
    constructor
    intro r a m
    change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact smul_assoc r (MulOpposite.unop a) m
  let F := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v v' z} k)
  let X : SimplicialObject (ModuleCat.{max u v v' z} k) :=
    coefficientBar.{u, v, max u v v' z} k A M
  let Y : SimplicialObject (ModuleCat.{max u v v' z} k) :=
    coefficientBar.{u, v', max u v v' z} k B N
  let cA : chainComplex k A M ≅ F.obj X :=
    chainComplexIso.{u, v, max u v v' z} k A M
  let cB : chainComplex k B N ≅ F.obj Y :=
    chainComplexIso.{u, v', max u v v' z} k B N
  let eA : AlgebraicTopology.NormalizedQuotient.obj X ≅ normalizedChainComplex k A M :=
    ModuleCat.Algebra.Hochschild.normalizationIso.{u, v, max u v v' z} k A M
  let eB : AlgebraicTopology.NormalizedQuotient.obj Y ≅ normalizedChainComplex k B N :=
    ModuleCat.Algebra.Hochschild.normalizationIso.{u, v', max u v v' z} k B N
  let pA := AlgebraicTopology.NormalizedQuotient.projection X
  let pB := AlgebraicTopology.NormalizedQuotient.projection Y
  let b : X ⟶ Y := coefficientBarMap.{u, v, v', z} g f hf
  let q := AlgebraicTopology.NormalizedQuotient.map b
  have hνA : normalizationProjection.{u, v, max u v v' z} k A M = (cA.hom ≫ pA) ≫ eA.hom := by rfl
  have hνB : normalizationProjection.{u, v', max u v v' z} k B N = (cB.hom ≫ pB) ≫ eB.hom := by rfl
  have hq : normalizedCoefficientMap.{u, v, v', z} g f hf = eA.inv ≫ q ≫ eB.hom := by rfl
  have hp : pA ≫ q = F.map b ≫ pB :=
    AlgebraicTopology.NormalizedQuotient.projection_map b
  have hc : coefficientChainMap.{u, v, v', z} g f hf ≫ cB.hom = cA.hom ≫ F.map b :=
    coefficientChainMap_comp_chainComplexIso.{u, v, v', z} g f hf
  rw [hνA, hq, hνB]
  calc
    ((cA.hom ≫ pA) ≫ eA.hom) ≫ (eA.inv ≫ q ≫ eB.hom) =
        cA.hom ≫ (pA ≫ q) ≫ eB.hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = cA.hom ≫ (F.map b ≫ pB) ≫ eB.hom := by rw [hp]
    _ = (cA.hom ≫ F.map b) ≫ pB ≫ eB.hom := by simp only [Category.assoc]
    _ = (coefficientChainMap.{u, v, v', z} g f hf ≫ cB.hom) ≫ pB ≫ eB.hom := by rw [hc]
    _ = coefficientChainMap.{u, v, v', z} g f hf ≫ ((cB.hom ≫ pB) ≫ eB.hom) := by
      simp only [Category.assoc]

/-- Let k be a commutative ring, A,B commutative k-algebras and M,N compatible coefficient modules
with symmetric right actions. Place the coefficients in a common universe T = max(u,v,v′,z),
where k,A,B lie in u,v,v′. Let g : A →ₐ[k] B be unital and f : M →ₗ[k] N. Assume f(a·m) =
g(a)·f(m). Let F_R be the chain map of lifted regular coefficients induced by g and F_M =
coefficientChainMap g f hf. For the symmetric shuffle pairings P_A and P_B from the tensor
product chain complexes, (F_R ⊗ F_M) ≫ P_B = P_A ≫ F_M. -/
@[reassoc]
theorem pairing_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max u v v' z} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max u v v' z} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max u v v' z} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max u v v' z} (R := k)
  HomologicalComplex.tensorHom
      (coefficientChainMap.{u, v, v', z} g
        (regularCoefficientMap g.toNonUnitalAlgHom :
          ULift.{max u v v' z} A →ₗ[k] ULift.{max u v v' z} B)
        (regularCoefficientMap_smul.{u, v, v', max u v v' z, max u v v' z}
          g.toNonUnitalAlgHom)) (coefficientChainMap.{u, v, v', z} g f hf) ≫
    pairing.{u, v', max u v v' z} k B N =
      pairing.{u, v, max u v v' z} k A M ≫ coefficientChainMap.{u, v, v', z} g f hf := by
  let : MonoidalCategoryStruct (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max u v v' z} (R := k)
  let : MonoidalCategory (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max u v v' z} (R := k)
  let : MonoidalPreadditive (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max u v v' z} (R := k)
  let : MonoidalLinear k (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max u v v' z} (R := k)
  let r : ULift.{max u v v' z} A →ₗ[k] ULift.{max u v v' z} B :=
    regularCoefficientMap g.toNonUnitalAlgHom
  let hr := regularCoefficientMap_smul.{u, v, v', max u v v' z, max u v v' z}
          g.toNonUnitalAlgHom
  let fR := coefficientChainMap.{u, v, v', z} g r hr
  let fM := coefficientChainMap.{u, v, v', z} g f hf
  let bR := coefficientBarMap.{u, v, v', z} g r hr
  let bM := coefficientBarMap.{u, v, v', z} g f hf
  let F := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v v' z} k)
  let cR := chainComplexIso.{u, v, max u v v' z} k A (ULift.{max u v v' z} A)
  let cM := chainComplexIso.{u, v, max u v v' z} k A M
  let dR := chainComplexIso.{u, v', max u v v' z} k B (ULift.{max u v v' z} B)
  let dM := chainComplexIso.{u, v', max u v v' z} k B N
  have hR : fR ≫ dR.hom = cR.hom ≫ F.map bR :=
    coefficientChainMap_comp_chainComplexIso.{u, v, v', z} g r hr
  have hM : fM ≫ dM.hom = cM.hom ≫ F.map bM :=
    coefficientChainMap_comp_chainComplexIso.{u, v, v', z} g f hf
  have hShuffle : HomologicalComplex.tensorHom (F.map bR) (F.map bM) ≫
      AlgebraicTopology.EilenbergZilber.alternatingPairing
        (coefficientBar.{u, v', max u v v' z} k B (ULift.{max u v v' z} B))
          (coefficientBar.{u, v', max u v v' z} k B N) =
    AlgebraicTopology.EilenbergZilber.alternatingPairing
      (coefficientBar.{u, v, max u v v' z} k A (ULift.{max u v v' z} A)) (coefficientBar.{u, v, max
          u v v' z} k A M) ≫
        F.map (bR ⊗ₘ bM) :=
    AlgebraicTopology.EilenbergZilber.alternatingPairing_naturality bR bM
  have hDiagonal : F.map (bR ⊗ₘ bM) ≫ diagonalChainMap.{u, v', max u v v' z} k B N =
      diagonalChainMap.{u, v, max u v v' z} k A M ≫ fM := diagonalChainMap_naturality.{u, v, v', z}
          g f hf
  change HomologicalComplex.tensorHom fR fM ≫
      (HomologicalComplex.tensorHom dR.hom dM.hom ≫
        AlgebraicTopology.EilenbergZilber.alternatingPairing
          (coefficientBar.{u, v', max u v v' z} k B (ULift.{max u v v' z} B))
            (coefficientBar.{u, v', max u v v' z} k B N) ≫
            diagonalChainMap.{u, v', max u v v' z} k B N) =
    (HomologicalComplex.tensorHom cR.hom cM.hom ≫
      AlgebraicTopology.EilenbergZilber.alternatingPairing
        (coefficientBar.{u, v, max u v v' z} k A (ULift.{max u v v' z} A)) (coefficientBar.{u, v,
            max u v v' z} k A M) ≫
          diagonalChainMap.{u, v, max u v v' z} k A M) ≫ fM
  calc
    _ = (HomologicalComplex.tensorHom fR fM ≫
        HomologicalComplex.tensorHom dR.hom dM.hom) ≫
        AlgebraicTopology.EilenbergZilber.alternatingPairing
          (coefficientBar.{u, v', max u v v' z} k B (ULift.{max u v v' z} B))
            (coefficientBar.{u, v', max u v v' z} k B N) ≫
            diagonalChainMap.{u, v', max u v v' z} k B N := by simp only [Category.assoc]
    _ = HomologicalComplex.tensorHom (fR ≫ dR.hom) (fM ≫ dM.hom) ≫
        AlgebraicTopology.EilenbergZilber.alternatingPairing
          (coefficientBar.{u, v', max u v v' z} k B (ULift.{max u v v' z} B))
            (coefficientBar.{u, v', max u v v' z} k B N) ≫
            diagonalChainMap.{u, v', max u v v' z} k B N := by rw
                [← HomologicalComplex.mapBifunctorMap_comp]
    _ = HomologicalComplex.tensorHom (cR.hom ≫ F.map bR) (cM.hom ≫ F.map bM) ≫
        AlgebraicTopology.EilenbergZilber.alternatingPairing
          (coefficientBar.{u, v', max u v v' z} k B (ULift.{max u v v' z} B))
            (coefficientBar.{u, v', max u v v' z} k B N) ≫
            diagonalChainMap.{u, v', max u v v' z} k B N := by rw [hR, hM]
    _ = HomologicalComplex.tensorHom cR.hom cM.hom ≫
        (HomologicalComplex.tensorHom (F.map bR) (F.map bM) ≫
          AlgebraicTopology.EilenbergZilber.alternatingPairing
            (coefficientBar.{u, v', max u v v' z} k B (ULift.{max u v v' z} B))
              (coefficientBar.{u, v', max u v v' z} k B N)) ≫
          diagonalChainMap.{u, v', max u v v' z} k B N := by
            unfold HomologicalComplex.tensorHom
            rw [HomologicalComplex.mapBifunctorMap_comp]
            simp only [Category.assoc]
    _ = HomologicalComplex.tensorHom cR.hom cM.hom ≫
        (AlgebraicTopology.EilenbergZilber.alternatingPairing
          (coefficientBar.{u, v, max u v v' z} k A (ULift.{max u v v' z} A))
            (coefficientBar.{u, v, max u v v' z} k A M) ≫
            F.map (bR ⊗ₘ bM)) ≫ diagonalChainMap.{u, v', max u v v' z} k B N := by rw [hShuffle]
    _ = HomologicalComplex.tensorHom cR.hom cM.hom ≫
        AlgebraicTopology.EilenbergZilber.alternatingPairing
          (coefficientBar.{u, v, max u v v' z} k A (ULift.{max u v v' z} A))
            (coefficientBar.{u, v, max u v v' z} k A M) ≫
            (F.map (bR ⊗ₘ bM) ≫ diagonalChainMap.{u, v', max u v v' z} k B N) := by simp only
                [Category.assoc]
    _ = _ := by rw [hDiagonal]; simp only [Category.assoc]

/-- Let k be a commutative ring, A,B commutative k-algebras and M,N compatible coefficient modules
with symmetric right actions. Place the coefficients in a common universe T = max(u,v,v′,z),
where k,A,B lie in u,v,v′. Let g : A →ₐ[k] B be unital and f : M →ₗ[k] N. Assume f(a·m) =
g(a)·f(m). Let F_R and F_M be the regular and coefficient chain maps, P_A,P_B the shuffle
pairings and π_A,π_B normalization. Then (F_R ⊗ F_M) ≫ (P_B ≫ π_B) = (P_A ≫ π_A) ≫
normalizedCoefficientMap. The inputs remain raw chain complexes and the pairing is normalized in
its target. -/
@[reassoc]
theorem pairing_normalizationProjection_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max u v v' z} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max u v v' z} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max u v v' z} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max u v v' z} (R := k)
  HomologicalComplex.tensorHom
      (coefficientChainMap.{u, v, v', z} g
        (regularCoefficientMap g.toNonUnitalAlgHom :
          ULift.{max u v v' z} A →ₗ[k] ULift.{max u v v' z} B)
        (regularCoefficientMap_smul.{u, v, v', max u v v' z, max u v v' z}
          g.toNonUnitalAlgHom)) (coefficientChainMap.{u, v, v', z} g f hf) ≫
    (pairing.{u, v', max u v v' z} k B N).postcomp
      (normalizationProjection.{u, v', max u v v' z} k B N) =
  (pairing.{u, v, max u v v' z} k A M).postcomp
      (normalizationProjection.{u, v, max u v v' z} k A M) ≫ normalizedCoefficientMap.{u, v, v', z}
          g f hf := by
  let : MonoidalCategoryStruct (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max u v v' z} (R := k)
  let : MonoidalCategory (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max u v v' z} (R := k)
  let : MonoidalPreadditive (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max u v v' z} (R := k)
  let : MonoidalLinear k (ModuleCat.{max u v v' z} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max u v v' z} (R := k)
  rw [HomologicalComplex.ChainGradedPairing.postcomp,
    HomologicalComplex.ChainGradedPairing.postcomp, ← Category.assoc, pairing_naturality.{u, v, v',
        z}]
  rw [Category.assoc, ← normalizationProjection_coefficientMap.{u, v, v', z}]
  simp only [Category.assoc]

end ModuleCat.Algebra.Hochschild.Symmetric

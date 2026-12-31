/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.NormalizedFaces
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ChainMap
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ProjectedShuffleBidegree
import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
/-!
# The shuffle map on normalized Moore complexes

For simplicial modules over a commutative ring, the ordinary shuffle sends normalized
inputs to normalized outputs. The retraction onto the Moore complex therefore preserves
the signed tensor sum, not just its homology class.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite HomologicalComplex
open AlgebraicTopology.ModuleMooreComplex
open scoped Simplicial TensorProduct

namespace AlgebraicTopology.EilenbergZilber

universe u
variable {k : Type u} [CommRing k]

/-- The normalized Moore chain complex of a simplicial module. -/
abbrev moore (X : SimplicialObject (ModuleCat.{u} k)) :=
  (normalizedMooreComplex (ModuleCat.{u} k)).obj X

/-- The shuffle chain map restricted to the normalized Moore complexes of two modules. -/
def normalizedShuffle (X Y : SimplicialObject (ModuleCat.{u} k)) :
    moore X ⊗ moore Y ⟶ moore (X ⊗ Y) :=
  HomologicalComplex.tensorHom (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y) ≫
    alternatingMap X Y ≫ DoldKan.PInftyToNormalizedMooreComplex (X ⊗ Y)

private theorem projected_value (X : SimplicialObject (ModuleCat.{u} k)) (n : ℕ)
    (z : normalizedSubmodule X n) : ((inclusionOfMooreComplexMap X).f n)
      ((DoldKan.PInftyToNormalizedMooreComplex X).f n z.val) = z.val := by
  obtain ⟨x, hx⟩ := (LinearMap.mem_range.mp (by rw [inclusion_range]; exact z.property) :
    ∃ x, ((inclusionOfMooreComplexMap X).f n).hom x = z.val)
  rw [← hx]
  have h := (DoldKan.splitMonoInclusionOfMooreComplexMap X).id
  have hh := congrArg (fun f ↦ (f.f n).hom x) h
  exact congrArg ((inclusionOfMooreComplexMap X).f n).hom hh

/-- Inclusion in the simplicial tensor product recovers the unprojected signed shuffle. -/
lemma normalizedShuffle_apply (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (x : (moore X).X p) (y : (moore Y).X q) :
    ((inclusionOfMooreComplexMap (X ⊗ Y)).f (p + q))
      ((normalizedShuffle X Y).f (p + q)
        (ιTensorObj (moore X) (moore Y) p q (p + q) rfl (x ⊗ₜ[k] y))) =
      shuffleBidegree X Y p q (((termEquiv X p x).val) ⊗ₜ[k] ((termEquiv Y q y).val)) := by
  simp only [normalizedShuffle, comp_f, ModuleCat.comp_apply]
  erw [comp_f, ModuleCat.comp_apply, alternatingMap_f]
  have h := ιTensorObj_comp_shuffleComponent X Y p q (p + q) rfl
  have hh := congrArg (fun f ↦ f.hom ((termEquiv X p x).val ⊗ₜ[k] (termEquiv Y q y).val)) h
  simp only [eqToHom_refl, Category.comp_id, ModuleCat.comp_apply] at hh
  have hi := ι_tensorHom_apply (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y)
    p q (p + q) rfl x y
  erw [hi]
  exact (congrArg (fun z ↦ (inclusionOfMooreComplexMap (X ⊗ Y)).f (p + q)
    ((DoldKan.PInftyToNormalizedMooreComplex (X ⊗ Y)).f (p + q) z)) hh).trans
      (projected_value _ _ ⟨_, shuffleBidegree_mem X Y p q (termEquiv X p x) (termEquiv Y q y)⟩)

end AlgebraicTopology.EilenbergZilber

/-!
The projected shuffle and Alexander–Whitney strict identity follows from the cutwise
identity followed by the two maps of the split Moore summand.

See S. Schwede and B. Shipley, Algebraic & Geometric Topology 3 (2003), §2.3,
equation (2.7), doi:10.2140/agt.2003.3.287.
-/

open AlgebraicTopology.DoldKan

namespace AlgebraicTopology.EilenbergZilber

universe v u

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  (X Y : SimplicialObject C)
  [HomologicalComplex.HasTensor ((alternatingFaceMapComplex C).obj X)
    ((alternatingFaceMapComplex C).obj Y)]

/-- The shuffle followed by Alexander–Whitney acts identically on the projected tensor summand. -/
theorem projected_shuffle_comp_aw :
    let projector := HomologicalComplex.tensorHom
      (K₁ := (alternatingFaceMapComplex C).obj X)
      (K₂ := (alternatingFaceMapComplex C).obj Y)
      (L₁ := (alternatingFaceMapComplex C).obj X)
      (L₂ := (alternatingFaceMapComplex C).obj Y)
      (PInfty : (alternatingFaceMapComplex C).obj X ⟶ _)
      (PInfty : (alternatingFaceMapComplex C).obj Y ⟶ _)
    projector ≫ alternatingMap X Y ≫ AlexanderWhitney.alternatingMap X Y ≫ projector =
      projector :=
  projected_alternatingMap_comp_alexanderWhitney_of_bidegrees X Y
    (ProjectedShuffleAlexanderWhitneyBidegreeIdentity X Y)

end

section

variable {R : Type u} [CommRing R] (X Y : SimplicialObject (ModuleCat.{u} R))

local notation "i" => inclusionOfMooreComplexMap
local notation "r" => PInftyToNormalizedMooreComplex
local notation "S" => alternatingMap X Y
local notation "A" => AlexanderWhitney.alternatingMap X Y
local notation "I" => HomologicalComplex.tensorHom (i X) (i Y)
local notation "Q" => HomologicalComplex.tensorHom (r X) (r Y)

/-- Alexander–Whitney on the Moore summands using the installed alternating-chain map. -/
noncomputable def mooreAlexanderWhitneyMap : moore (X ⊗ Y) ⟶ moore X ⊗ moore Y :=
  i (X ⊗ Y) ≫ A ≫ Q

@[reassoc]
private lemma mooreProjectionTensor_naturality
    {X' Y' : SimplicialObject (ModuleCat.{u} R)} (f : X ⟶ X') (g : Y ⟶ Y') :
    HomologicalComplex.tensorHom ((alternatingFaceMapComplex _).map f)
      ((alternatingFaceMapComplex _).map g) ≫ HomologicalComplex.tensorHom (r X') (r Y') =
    Q ≫ HomologicalComplex.tensorHom ((normalizedMooreComplex _).map f)
      ((normalizedMooreComplex _).map g) := by
  let F := curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.down ℕ
  let fK := AlternatingFaceMapComplex.map f
  let gK := AlternatingFaceMapComplex.map g
  let fN := NormalizedMooreComplex.map f
  let gN := NormalizedMooreComplex.map g
  change HomologicalComplex.tensorHom fK gK ≫ HomologicalComplex.tensorHom (r X') (r Y') =
    HomologicalComplex.tensorHom (r X) (r Y) ≫ HomologicalComplex.tensorHom fN gN
  have hf : fK ≫ r X' = r X ≫ fN := PInftyToNormalizedMooreComplex_naturality f
  have hg : gK ≫ r Y' = r Y ≫ gN := PInftyToNormalizedMooreComplex_naturality g
  calc
    _ = mapBifunctorMap (fK ≫ r X') (gK ≫ r Y') F c :=
      (mapBifunctorMap_comp F c fK (r X') gK (r Y')).symm
    _ = mapBifunctorMap (r X ≫ fN) (r Y ≫ gN) F c := by rw [hf, hg]
    _ = _ := mapBifunctorMap_comp F c (r X) fN (r Y) gN

/-- The Alexander–Whitney map on normalized Moore chains is natural in both inputs. -/
theorem mooreAlexanderWhitneyMap_naturality
    {X' Y' : SimplicialObject (ModuleCat.{u} R)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (normalizedMooreComplex _).map (f ⊗ₘ g) ≫ mooreAlexanderWhitneyMap X' Y' =
      mooreAlexanderWhitneyMap X Y ≫ HomologicalComplex.tensorHom
        ((normalizedMooreComplex _).map f) ((normalizedMooreComplex _).map g) := by
  let K := alternatingFaceMapComplex (ModuleCat.{u} R)
  let N := normalizedMooreComplex (ModuleCat.{u} R)
  let t := f ⊗ₘ g
  let Q' := HomologicalComplex.tensorHom (r X') (r Y')
  have hi : N.map t ≫ i (X' ⊗ Y') = i (X ⊗ Y) ≫ K.map t :=
    (inclusionOfMooreComplex (ModuleCat.{u} R)).naturality t
  have ha : K.map t ≫ AlexanderWhitney.alternatingMap X' Y' =
      A ≫ HomologicalComplex.tensorHom (K.map f) (K.map g) :=
    AlexanderWhitney.alternatingMap_naturality f g
  have hq : HomologicalComplex.tensorHom (K.map f) (K.map g) ≫ Q' =
      Q ≫ HomologicalComplex.tensorHom (N.map f) (N.map g) :=
    mooreProjectionTensor_naturality X Y f g
  have hStart : N.map t ≫ mooreAlexanderWhitneyMap X' Y' =
      (N.map t ≫ i (X' ⊗ Y')) ≫ AlexanderWhitney.alternatingMap X' Y' ≫ Q' := by
    change N.map t ≫ i (X' ⊗ Y') ≫ AlexanderWhitney.alternatingMap X' Y' ≫ Q' =
      (N.map t ≫ i (X' ⊗ Y')) ≫ AlexanderWhitney.alternatingMap X' Y' ≫ Q'
    exact (Category.assoc (N.map t) (i (X' ⊗ Y'))
      (AlexanderWhitney.alternatingMap X' Y' ≫ Q')).symm
  have hInclusion :
      (N.map t ≫ i (X' ⊗ Y')) ≫ AlexanderWhitney.alternatingMap X' Y' ≫ Q' =
        i (X ⊗ Y) ≫ (K.map t ≫ AlexanderWhitney.alternatingMap X' Y') ≫ Q' := by
    rw [hi] <;> simp only [Category.assoc]
  have hAlexanderWhitney :
      i (X ⊗ Y) ≫ (K.map t ≫ AlexanderWhitney.alternatingMap X' Y') ≫ Q' =
        i (X ⊗ Y) ≫ A ≫ (HomologicalComplex.tensorHom (K.map f) (K.map g) ≫ Q') := by
    rw [ha] <;> simp only [Category.assoc]
  have hProjection :
      i (X ⊗ Y) ≫ A ≫ (HomologicalComplex.tensorHom (K.map f) (K.map g) ≫ Q') =
        mooreAlexanderWhitneyMap X Y ≫ HomologicalComplex.tensorHom (N.map f) (N.map g) := by
    rw [hq]
    let tN := HomologicalComplex.tensorHom (N.map f) (N.map g)
    change i (X ⊗ Y) ≫ (A ≫ Q ≫ tN) = (i (X ⊗ Y) ≫ (A ≫ Q)) ≫ tN
    have hInner : A ≫ Q ≫ tN = (A ≫ Q) ≫ tN := (Category.assoc A Q tN).symm
    have hOuter : i (X ⊗ Y) ≫ ((A ≫ Q) ≫ tN) = (i (X ⊗ Y) ≫ (A ≫ Q)) ≫ tN :=
      (Category.assoc (i (X ⊗ Y)) (A ≫ Q) tN).symm
    exact (congrArg (i (X ⊗ Y) ≫ ·) hInner).trans hOuter
  exact hStart.trans (hInclusion.trans (hAlexanderWhitney.trans hProjection))

/-- The normalized Moore shuffle agrees with the alternating-chain shuffle after inclusion. -/
@[reassoc]
theorem normalizedShuffle_comp_mooreInclusion :
    normalizedShuffle X Y ≫ inclusionOfMooreComplexMap (X ⊗ Y) =
      HomologicalComplex.tensorHom (inclusionOfMooreComplexMap X) (inclusionOfMooreComplexMap Y) ≫
        alternatingMap X Y := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  change p + q = n at hpq
  subst n
  change ιTensorObj (moore X) (moore Y) p q (p + q) rfl ≫
      (normalizedShuffle X Y ≫ i (X ⊗ Y)).f (p + q) =
    ιTensorObj (moore X) (moore Y) p q (p + q) rfl ≫ (I ≫ S).f (p + q)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.ι_tensorHom_assoc,
    alternatingMap_f, ιTensorObj_comp_shuffleComponent, eqToHom_refl, Category.comp_id]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change ((i (X ⊗ Y)).f (p + q))
      ((normalizedShuffle X Y).f (p + q)
        (ιTensorObj (moore X) (moore Y) p q (p + q) rfl (x ⊗ₜ[R] y))) =
    shuffleBidegree X Y p q (((i X).f p ⊗ₘ (i Y).f q) (x ⊗ₜ[R] y))
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  simpa only [AlgebraicTopology.ModuleMooreComplex.termEquiv_value] using
    normalizedShuffle_apply X Y p q x y

@[reassoc]
private lemma mooreInclusionTensor_naturality
    {X' Y' : SimplicialObject (ModuleCat.{u} R)} (f : X ⟶ X') (g : Y ⟶ Y') :
    HomologicalComplex.tensorHom ((normalizedMooreComplex _).map f)
      ((normalizedMooreComplex _).map g) ≫
      HomologicalComplex.tensorHom (i X') (i Y') =
    I ≫ HomologicalComplex.tensorHom ((alternatingFaceMapComplex _).map f)
      ((alternatingFaceMapComplex _).map g) := by
  let F := curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.down ℕ
  let fK := AlternatingFaceMapComplex.map f
  let gK := AlternatingFaceMapComplex.map g
  let fN := NormalizedMooreComplex.map f
  let gN := NormalizedMooreComplex.map g
  let iX : NormalizedMooreComplex.obj X ⟶ AlternatingFaceMapComplex.obj X := i X
  let iY : NormalizedMooreComplex.obj Y ⟶ AlternatingFaceMapComplex.obj Y := i Y
  let iX' : NormalizedMooreComplex.obj X' ⟶ AlternatingFaceMapComplex.obj X' := i X'
  let iY' : NormalizedMooreComplex.obj Y' ⟶ AlternatingFaceMapComplex.obj Y' := i Y'
  change HomologicalComplex.tensorHom fN gN ≫ HomologicalComplex.tensorHom iX' iY' =
    HomologicalComplex.tensorHom iX iY ≫ HomologicalComplex.tensorHom fK gK
  have hf : fN ≫ iX' = iX ≫ fK := (inclusionOfMooreComplex (ModuleCat.{u} R)).naturality f
  have hg : gN ≫ iY' = iY ≫ gK := (inclusionOfMooreComplex (ModuleCat.{u} R)).naturality g
  calc
    _ = mapBifunctorMap (fN ≫ iX') (gN ≫ iY') F c :=
      (mapBifunctorMap_comp F c fN iX' gN iY').symm
    _ = mapBifunctorMap (iX ≫ fK) (iY ≫ gK) F c := by rw [hf, hg]
    _ = _ := mapBifunctorMap_comp F c iX fK iY gK

/-- The normalized Moore shuffle is natural in both simplicial modules. -/
theorem normalizedShuffle_naturality
    {X' Y' : SimplicialObject (ModuleCat.{u} R)} (f : X ⟶ X') (g : Y ⟶ Y') :
    HomologicalComplex.tensorHom ((normalizedMooreComplex _).map f)
      ((normalizedMooreComplex _).map g) ≫ normalizedShuffle X' Y' =
    normalizedShuffle X Y ≫ (normalizedMooreComplex _).map (f ⊗ₘ g) := by
  let K := alternatingFaceMapComplex (ModuleCat.{u} R)
  let N := normalizedMooreComplex (ModuleCat.{u} R)
  let t := f ⊗ₘ g
  let fK := HomologicalComplex.tensorHom (K.map f) (K.map g)
  let fN := HomologicalComplex.tensorHom (N.map f) (N.map g)
  let I' := HomologicalComplex.tensorHom (i X') (i Y')
  have hi : N.map t ≫ i (X' ⊗ Y') = i (X ⊗ Y) ≫ K.map t :=
    (inclusionOfMooreComplex (ModuleCat.{u} R)).naturality t
  have hTensor : fN ≫ I' = I ≫ fK := mooreInclusionTensor_naturality X Y f g
  have hShuffle : fK ≫ alternatingMap X' Y' = S ≫ K.map t := alternatingMap_naturality f g
  apply (cancel_mono (i (X' ⊗ Y'))).mp
  change (fN ≫ normalizedShuffle X' Y') ≫ i (X' ⊗ Y') =
    (normalizedShuffle X Y ≫ N.map t) ≫ i (X' ⊗ Y')
  calc
    _ = (fN ≫ I') ≫ alternatingMap X' Y' := by
      simp only [I', Category.assoc, normalizedShuffle_comp_mooreInclusion X' Y']
    _ = (I ≫ fK) ≫ alternatingMap X' Y' :=
      congrArg (· ≫ alternatingMap X' Y') hTensor
    _ = I ≫ S ≫ K.map t := by rw [Category.assoc, hShuffle]
    _ = (normalizedShuffle X Y ≫ i (X ⊗ Y)) ≫ K.map t := by
      rw [normalizedShuffle_comp_mooreInclusion X Y, Category.assoc]
    _ = _ := by rw [Category.assoc, ← hi, ← Category.assoc]

/-- Alexander–Whitney is a strict left inverse to the shuffle on normalized Moore chains. -/
theorem normalizedShuffle_comp_mooreAlexanderWhitneyMap :
    normalizedShuffle X Y ≫ mooreAlexanderWhitneyMap X Y = 𝟙 (moore X ⊗ moore Y) := by
  let P : ((alternatingFaceMapComplex _).obj X) ⊗ ((alternatingFaceMapComplex _).obj Y) ⟶
      ((alternatingFaceMapComplex _).obj X) ⊗ ((alternatingFaceMapComplex _).obj Y) :=
    HomologicalComplex.tensorHom
      (PInfty : (alternatingFaceMapComplex _).obj X ⟶ _)
      (PInfty : (alternatingFaceMapComplex _).obj Y ⟶ _)
  have hI : I ≫ P = I := by
    dsimp only [P]
    rw [← HomologicalComplex.mapBifunctorMap_comp]
    simp only [inclusionOfMooreComplexMap_comp_PInfty]
  have hQ : P ≫ Q = Q := by
    dsimp only [P]
    rw [← HomologicalComplex.mapBifunctorMap_comp]
    simp only [PInfty_comp_PInftyToNormalizedMooreComplex]
  have hIQ : I ≫ Q = 𝟙 (moore X ⊗ moore Y) := by
    let F := curriedTensor (ModuleCat.{u} R)
    let c := ComplexShape.down ℕ
    let iX : NormalizedMooreComplex.obj X ⟶ AlternatingFaceMapComplex.obj X := i X
    let iY : NormalizedMooreComplex.obj Y ⟶ AlternatingFaceMapComplex.obj Y := i Y
    change HomologicalComplex.tensorHom iX iY ≫ Q = _
    have hx : iX ≫ r X = 𝟙 (NormalizedMooreComplex.obj X) :=
      (splitMonoInclusionOfMooreComplexMap X).id
    have hy : iY ≫ r Y = 𝟙 (NormalizedMooreComplex.obj Y) :=
      (splitMonoInclusionOfMooreComplexMap Y).id
    calc
      _ = mapBifunctorMap (iX ≫ r X) (iY ≫ r Y) F c :=
        (mapBifunctorMap_comp F c iX (r X) iY (r Y)).symm
      _ = mapBifunctorMap (𝟙 (NormalizedMooreComplex.obj X))
          (𝟙 (NormalizedMooreComplex.obj Y)) F c := by rw [hx, hy]
      _ = _ := mapBifunctorMap_id F c (NormalizedMooreComplex.obj X) (NormalizedMooreComplex.obj Y)
  have h : P ≫ S ≫ A ≫ P = P := projected_shuffle_comp_aw X Y
  have hStart : normalizedShuffle X Y ≫ mooreAlexanderWhitneyMap X Y = I ≫ S ≫ A ≫ Q := by
    change normalizedShuffle X Y ≫ i (X ⊗ Y) ≫ A ≫ Q = _
    rw [normalizedShuffle_comp_mooreInclusion_assoc X Y]
  have hInsert : I ≫ S ≫ A ≫ Q = (I ≫ P) ≫ S ≫ A ≫ (P ≫ Q) := by rw [hI, hQ]
  have hReassociate : (I ≫ P) ≫ S ≫ A ≫ (P ≫ Q) = I ≫ (P ≫ S ≫ A ≫ P) ≫ Q := by
    simp only [Category.assoc]
  have hCollapse : I ≫ (P ≫ S ≫ A ≫ P) ≫ Q = I ≫ P ≫ Q :=
    congrArg (fun a => I ≫ a ≫ Q) h
  have hProjection : I ≫ P ≫ Q = I ≫ Q := congrArg (fun a => I ≫ a) hQ
  exact hStart.trans (hInsert.trans (hReassociate.trans (hCollapse.trans (hProjection.trans hIQ))))

end

end AlgebraicTopology.EilenbergZilber

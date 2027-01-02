/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: @toskua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor

/-!
# Preservation of the boundary kernel of a complex

The incoming-image comparison and preservation of abelian images identify the
image of the native boundary kernel under a homology-preserving functor. The
comparison retains the inclusion into the complex term and the maps induced by
morphisms of complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v u' v' w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]

private theorem incomingImageKernelIso_hom_toTerm (K : HomologicalComplex C c) (i : ι) :
    (incomingImageKernelIso K i).hom ≫ kernel.ι (K.homologyπ i) ≫ K.iCycles i =
      Abelian.image.ι (K.d (c.prev i) i) :=
  Eq.trans (Category.assoc _ _ _).symm
    (Eq.trans
      (congrArg (fun m => m ≫ K.iCycles i) (incomingImageKernelIso_hom_ι K i))
      (boundaryCyclesMap_i K (c.prev i) i))

/-- The canonical isomorphism on the actual boundary kernels. -/
def mapBoundariesIso (K : HomologicalComplex C c) (i : ι) :
    F.obj (K.boundaries i) ≅ ((F.mapHomologicalComplex c).obj K).boundaries i := by
  let d := K.d (c.prev i) i
  letI : PreservesColimit (parallelPair d 0) F :=
    Functor.PreservesHomology.preservesCokernel F d
  letI : PreservesLimit (parallelPair (cokernel.π d) 0) F :=
    Functor.PreservesHomology.preservesKernel F (cokernel.π d)
  exact F.mapIso (incomingImageKernelIso K i).symm ≪≫
    Abelian.PreservesImage.iso F d ≪≫ incomingImageKernelIso ((F.mapHomologicalComplex c).obj K) i

/-- The comparison retains the inclusion of the boundary kernel into the term. -/
@[reassoc]
theorem mapBoundariesIso_hom_toTerm (K : HomologicalComplex C c) (i : ι) :
    (mapBoundariesIso F K i).hom ≫
      kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
        ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (kernel.ι (K.homologyπ i) ≫ K.iCycles i) := by
  let M := (F.mapHomologicalComplex c).obj K
  let d := K.d (c.prev i) i
  let bK : K.boundaries i ⟶ K.X i := kernel.ι (K.homologyπ i) ≫ K.iCycles i
  let bM : M.boundaries i ⟶ M.X i := kernel.ι (M.homologyπ i) ≫ M.iCycles i
  let eK := incomingImageKernelIso K i
  let eM := incomingImageKernelIso M i
  let : PreservesColimit (parallelPair d 0) F :=
    Functor.PreservesHomology.preservesCokernel F d
  let : PreservesLimit (parallelPair (cokernel.π d) 0) F :=
    Functor.PreservesHomology.preservesKernel F (cokernel.π d)
  let eI : F.obj (Abelian.image d) ≅ Abelian.image (M.d (c.prev i) i) :=
    Abelian.PreservesImage.iso F d
  let a := F.map eK.inv
  have hK : eK.hom ≫ bK = Abelian.image.ι d := incomingImageKernelIso_hom_toTerm K i
  have hM : eM.hom ≫ bM = Abelian.image.ι (M.d (c.prev i) i) :=
    incomingImageKernelIso_hom_toTerm M i
  have hI : eI.hom ≫ Abelian.image.ι (M.d (c.prev i) i) = F.map (Abelian.image.ι d) :=
    Abelian.PreservesImage.iso_hom_ι F d
  have hKInv : eK.inv ≫ Abelian.image.ι d = bK := (Iso.inv_comp_eq eK).2 hK.symm
  have hMap : a ≫ F.map (Abelian.image.ι d) = F.map bK :=
    Eq.trans (F.map_comp eK.inv (Abelian.image.ι d)).symm (F.congr_map hKInv)
  change (a ≫ eI.hom ≫ eM.hom) ≫ bM = F.map bK
  exact Eq.trans (Category.assoc a (eI.hom ≫ eM.hom) bM)
    (Eq.trans (congrArg (fun m => a ≫ m) (Category.assoc eI.hom eM.hom bM))
      (Eq.trans (congrArg (fun m => a ≫ eI.hom ≫ m) hM)
        (Eq.trans (congrArg (fun m => a ≫ m) hI) hMap)))

private theorem boundariesMap_toTerm {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : ι) :
    boundariesMap f i ≫ (kernel.ι (L.homologyπ i) ≫ L.iCycles i) =
      (kernel.ι (K.homologyπ i) ≫ K.iCycles i) ≫ f.f i :=
  Eq.trans (Category.assoc _ _ _).symm
    (Eq.trans (congrArg (fun m => m ≫ L.iCycles i) (boundariesMap_ι f i))
      (Eq.trans (Category.assoc _ _ _)
        (Eq.trans (congrArg (fun m => kernel.ι (K.homologyπ i) ≫ m) (cyclesMap_i f i))
          (Category.assoc _ _ _).symm)))

/-- The boundary-kernel comparison is natural for the actual maps of complexes. -/
@[reassoc]
theorem mapBoundariesIso_hom_naturality {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : ι) :
    F.map (boundariesMap f i) ≫ (mapBoundariesIso F L i).hom =
      (mapBoundariesIso F K i).hom ≫ boundariesMap ((F.mapHomologicalComplex c).map f) i := by
  let M := (F.mapHomologicalComplex c).obj K
  let N := (F.mapHomologicalComplex c).obj L
  let g : M ⟶ N := (F.mapHomologicalComplex c).map f
  let bK : K.boundaries i ⟶ K.X i := kernel.ι (K.homologyπ i) ≫ K.iCycles i
  let bL : L.boundaries i ⟶ L.X i := kernel.ι (L.homologyπ i) ≫ L.iCycles i
  let bM : M.boundaries i ⟶ M.X i := kernel.ι (M.homologyπ i) ≫ M.iCycles i
  let bN : N.boundaries i ⟶ N.X i := kernel.ι (N.homologyπ i) ≫ N.iCycles i
  let a := boundariesMap f i
  let a' := boundariesMap g i
  let eK := mapBoundariesIso F K i
  let eL := mapBoundariesIso F L i
  have hK : eK.hom ≫ bM = F.map bK := mapBoundariesIso_hom_toTerm F K i
  have hL : eL.hom ≫ bN = F.map bL := mapBoundariesIso_hom_toTerm F L i
  have hOriginal : a ≫ bL = bK ≫ f.f i := boundariesMap_toTerm f i
  have hMapped : a' ≫ bN = bM ≫ g.f i := boundariesMap_toTerm g i
  have hMap : F.map a ≫ F.map bL = F.map bK ≫ g.f i :=
    Eq.trans (F.map_comp a bL).symm (Eq.trans (F.congr_map hOriginal) (F.map_comp bK (f.f i)))
  let : Mono bN := mono_comp (kernel.ι (N.homologyπ i)) (N.iCycles i)
  change F.map a ≫ eL.hom = eK.hom ≫ a'
  apply (cancel_mono bN).1
  have hLeft : (F.map a ≫ eL.hom) ≫ bN = F.map bK ≫ g.f i :=
    Eq.trans (Category.assoc (F.map a) eL.hom bN)
      (Eq.trans (congrArg (fun m => F.map a ≫ m) hL) hMap)
  have hRight : (eK.hom ≫ a') ≫ bN = F.map bK ≫ g.f i :=
    Eq.trans (Category.assoc eK.hom a' bN)
      (Eq.trans (congrArg (fun m => eK.hom ≫ m) hMapped)
        (Eq.trans (Category.assoc eK.hom bM (g.f i)).symm
          (congrArg (fun m => m ≫ g.f i) hK)))
  exact Eq.trans hLeft hRight.symm

/-- Transporting a mapped boundary map through both comparisons gives the native map. -/
@[reassoc]
theorem mapBoundariesIso_inv_map_boundariesMap_hom {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : ι) :
    (mapBoundariesIso F K i).inv ≫ F.map (boundariesMap f i) ≫
        (mapBoundariesIso F L i).hom =
      boundariesMap ((F.mapHomologicalComplex c).map f) i :=
  Eq.trans
    (congrArg (fun m => (mapBoundariesIso F K i).inv ≫ m)
      (mapBoundariesIso_hom_naturality F f i))
    (Iso.inv_hom_id_assoc _ _)

end HomologicalComplex

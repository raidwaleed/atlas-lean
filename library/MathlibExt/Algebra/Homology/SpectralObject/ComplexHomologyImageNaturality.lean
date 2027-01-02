/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.ComplexHomologyImageFiltration

/-!
# Naturality of the ordinary homology images of a complex diagram

A natural transformation gives the actual maps of the images in top
homology. These maps commute with the ordered inclusions and descend
through the actual adjacent-step cokernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderTop I] {F G : I ⥤ CochainComplex C ℤ}
  (η : F ⟶ G)

/-- The natural transformation gives an actual square between the maps to top homology. -/
def ordinaryHomologyToTopArrow (n : ℤ) (i : I) :
    Arrow.mk (ordinaryHomologyToTop F n i) ⟶ Arrow.mk (ordinaryHomologyToTop G n i) :=
  Arrow.homMk (homologyMap (η.app i) n) (homologyMap (η.app ⊤) n) (by
    let t : i ⟶ ⊤ := homOfLE le_top
    let H := homologyFunctor C (.up ℤ) n
    change H.map (η.app i) ≫ H.map (G.map t) = H.map (F.map t) ≫ H.map (η.app ⊤)
    exact (H.map_comp (η.app i) (G.map t)).symm.trans
      ((H.congr_map (η.naturality t).symm).trans (H.map_comp (F.map t) (η.app ⊤))))

/-- The actual map between the images of the two ordinary homology maps. -/
def ordinaryHomologyImageMap (n : ℤ) (i : I) :
    Limits.image (ordinaryHomologyToTop F n i) ⟶
      Limits.image (ordinaryHomologyToTop G n i) :=
  Limits.image.map (ordinaryHomologyToTopArrow η n i)

@[reassoc]
theorem ordinaryHomologyImageMap_ι (n : ℤ) (i : I) :
    ordinaryHomologyImageMap η n i ≫ Limits.image.ι (ordinaryHomologyToTop G n i) =
      Limits.image.ι (ordinaryHomologyToTop F n i) ≫ homologyMap (η.app ⊤) n :=
  Limits.image.map_ι (ordinaryHomologyToTopArrow η n i)

@[reassoc]
theorem ordinaryHomologyImageMap_ordered (n : ℤ) {i j : I} (h : i ≤ j) :
    ordinaryHomologyImageFiltrationStep F n h ≫ ordinaryHomologyImageMap η n j =
      ordinaryHomologyImageMap η n i ≫ ordinaryHomologyImageFiltrationStep G n h := by
  apply (cancel_mono (Limits.image.ι (ordinaryHomologyToTop G n j))).1
  let a := ordinaryHomologyImageFiltrationStep F n h
  let b := ordinaryHomologyImageFiltrationStep G n h
  let m := ordinaryHomologyImageMap η n i
  let ℓ := ordinaryHomologyImageMap η n j
  let jF := Limits.image.ι (ordinaryHomologyToTop F n j)
  let jG := Limits.image.ι (ordinaryHomologyToTop G n j)
  let iF := Limits.image.ι (ordinaryHomologyToTop F n i)
  let iG := Limits.image.ι (ordinaryHomologyToTop G n i)
  let t := homologyMap (η.app ⊤) n
  change (a ≫ ℓ) ≫ jG = (m ≫ b) ≫ jG
  have hj : ℓ ≫ jG = jF ≫ t := ordinaryHomologyImageMap_ι η n j
  have hi : m ≫ iG = iF ≫ t := ordinaryHomologyImageMap_ι η n i
  have hF : a ≫ jF = iF := ordinaryHomologyImageFiltrationStep_ι F n h
  have hG : b ≫ jG = iG := ordinaryHomologyImageFiltrationStep_ι G n h
  calc
    _ = a ≫ (ℓ ≫ jG) := Category.assoc _ _ _
    _ = a ≫ (jF ≫ t) := congrArg (fun z => a ≫ z) hj
    _ = (a ≫ jF) ≫ t := (Category.assoc _ _ _).symm
    _ = iF ≫ t := congrArg (fun z => z ≫ t) hF
    _ = m ≫ iG := hi.symm
    _ = m ≫ (b ≫ jG) := congrArg (fun z => m ≫ z) hG.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The descended map on the cokernel of the actual ordered image inclusion. -/
def ordinaryHomologyImageGradeMap (n : ℤ) {i j : I} (h : i ≤ j) :
    cokernel (ordinaryHomologyImageFiltrationStep F n h) ⟶
      cokernel (ordinaryHomologyImageFiltrationStep G n h) :=
  cokernel.desc (ordinaryHomologyImageFiltrationStep F n h)
    (ordinaryHomologyImageMap η n j ≫ cokernel.π (ordinaryHomologyImageFiltrationStep G n h))
    (by
      rw [← Category.assoc, ordinaryHomologyImageMap_ordered η n h, Category.assoc,
        cokernel.condition, comp_zero])

@[reassoc]
theorem ordinaryHomologyImageGradeMap_π (n : ℤ) {i j : I} (h : i ≤ j) :
    cokernel.π (ordinaryHomologyImageFiltrationStep F n h) ≫
        ordinaryHomologyImageGradeMap η n h =
      ordinaryHomologyImageMap η n j ≫ cokernel.π (ordinaryHomologyImageFiltrationStep G n h) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Abelian.SpectralObject

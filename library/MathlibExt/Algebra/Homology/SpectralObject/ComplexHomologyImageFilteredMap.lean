/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.ComplexHomologyImageAbutmentNaturality
public import MathlibExt.CategoryTheory.Filtration.ReindexAlongIso

/-! The native filtered morphism on reindexed homology images with specified abutment maps. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Abelian.SpectralObject

universe u v w uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderTop I] {J : Type uJ} [Category.{vJ} J]
  {F G : I ⥤ CochainComplex C ℤ}

/-- The native map has the original image maps on the reindexed stages and the given map on the abutment. -/
def ordinaryHomologyImageReindexedMap (η : F ⟶ G) (K : J ⥤ I) (n : ℤ) {A B : C}
    (eF : (F.obj ⊤).homology n ≅ A) (eG : (G.obj ⊤).homology n ≅ B) (q : A ⟶ B)
    (h : homologyMap (η.app ⊤) n ≫ eG.hom = eF.hom ≫ q) :
    FilteredObject.reindexAlongIso (ordinaryHomologyImageFilteredObject F n) K eF ⟶
      FilteredObject.reindexAlongIso (ordinaryHomologyImageFilteredObject G n) K eG :=
  FilteredObject.homMk
    (F := FilteredObject.reindexAlongIso (ordinaryHomologyImageFilteredObject F n) K eF)
    (G := FilteredObject.reindexAlongIso (ordinaryHomologyImageFilteredObject G n) K eG)
    q (fun j => ordinaryHomologyImageMap η n (K.obj j))
    (fun j => ordinaryHomologyImageMap_ι_transport η n (K.obj j) eF.hom eG.hom q h)

end CategoryTheory.Abelian.SpectralObject

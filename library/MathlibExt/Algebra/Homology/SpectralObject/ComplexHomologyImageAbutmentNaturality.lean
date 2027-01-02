/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.ComplexHomologyImageNaturality

/-! The ordinary homology image inclusion under a map of abutment objects. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderTop I] {F G : I ⥤ CochainComplex C ℤ}
  (η : F ⟶ G) {A B : C}

/-- Postcomposing the ordinary image inclusions with compatible maps from
top homology gives a natural square over the new abutment objects. -/
theorem ordinaryHomologyImageMap_ι_transport (n : ℤ) (i : I)
    (eF : (F.obj ⊤).homology n ⟶ A) (eG : (G.obj ⊤).homology n ⟶ B) (q : A ⟶ B)
    (h : homologyMap (η.app ⊤) n ≫ eG = eF ≫ q) :
    ordinaryHomologyImageMap η n i ≫
        (Limits.image.ι (ordinaryHomologyToTop G n i) ≫ eG) =
      (Limits.image.ι (ordinaryHomologyToTop F n i) ≫ eF) ≫ q := by
  let jF := Limits.image.ι (ordinaryHomologyToTop F n i)
  let jG := Limits.image.ι (ordinaryHomologyToTop G n i)
  let a := ordinaryHomologyImageMap η n i
  let t := homologyMap (η.app ⊤) n
  have hm : a ≫ jG = jF ≫ t := ordinaryHomologyImageMap_ι η n i
  have h₁ : a ≫ (jG ≫ eG) = (a ≫ jG) ≫ eG := (Category.assoc a jG eG).symm
  have h₂ : (a ≫ jG) ≫ eG = (jF ≫ t) ≫ eG :=
    congrArg (fun z : Limits.image (ordinaryHomologyToTop F n i) ⟶ (G.obj ⊤).homology n =>
      z ≫ eG) hm
  have h₃ : (jF ≫ t) ≫ eG = jF ≫ (t ≫ eG) := Category.assoc jF t eG
  have h₄ : jF ≫ (t ≫ eG) = jF ≫ (eF ≫ q) :=
    congrArg (fun z : (F.obj ⊤).homology n ⟶ B => jF ≫ z) h
  have h₅ : jF ≫ (eF ≫ q) = (jF ≫ eF) ≫ q := (Category.assoc jF eF q).symm
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

end CategoryTheory.Abelian.SpectralObject

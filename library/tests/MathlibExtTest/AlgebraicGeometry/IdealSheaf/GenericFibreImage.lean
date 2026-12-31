/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IdealSheaf.GenericFibreImage

/-!
# The comparison isomorphism on the generic fibre

Check its compatibility both with the original map to the total scheme and with the
structure map to the spectrum of the residue field at the generic point.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

example {X S C : Scheme.{u}} [IsIntegral S] (q : X ⟶ S)
    (i : C ⟶ q.fiber (genericPoint S)) [IsClosedImmersion i] :
    let η := genericPoint S
    let p := i ≫ q.fiberι η
    let f := p.imageι ≫ q
    ∃ e : C ≅ f.fiber η, e.hom ≫ f.fiberι η ≫ p.imageι = p ∧
      e.hom ≫ f.fiberToSpecResidueField η = i ≫ q.fiberToSpecResidueField η := by
  intro η p f
  have h := q.isPullback_genericFiber_image i
  let e : C ≅ f.fiber η := h.isoPullback
  have he : e.hom ≫ f.fiberι η = p.toImage := h.isoPullback_hom_fst
  exact ⟨e, by rw [← Category.assoc, he, Scheme.Hom.toImage_imageι], h.isoPullback_hom_snd⟩

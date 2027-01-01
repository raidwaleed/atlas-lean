/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactWindowCompression
public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompressionExactFunctor

/-!
# Exact coefficient transport of graded window compression

An additive functor preserving finite limits and colimits carries a graded
window compression to the compression of its coefficient images. The first
cokernel and last kernel comparisons use their respective original arrows;
these arrows need not have the same source or target.

The comparison preserves the middle object and is natural for all native
window maps and indexed families. Its cyclic specialization is the existing
exact-functor comparison of cyclic compression.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uJ vJ

namespace CategoryTheory.ShortComplex.ExactWindowCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Applying the coefficient functor preserves the original zero composites
of the graded window. -/
theorem mappedIsComplex (S : ComposableArrows C 4) (hS : S.IsComplex) :
    ((F.mapComposableArrows 4).obj S).IsComplex where
  zero i hi := by
    change F.map (S.map' i (i + 1)) ≫ F.map (S.map' (i + 1) (i + 2)) = 0
    rw [← F.map_comp, hS.zero i hi, F.map_zero]

variable (S : ComposableArrows C 4) (hS : S.IsComplex)

/-- The canonical coefficient comparison uses the preserved first cokernel,
the identity on the original middle object, and the preserved last kernel. -/
def mapFunctorIso : (compressed S hS).map F ≅
    compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS) :=
  ShortComplex.isoMk (PreservesCokernel.iso F (S.map' 0 1))
    (Iso.refl (F.obj (S.obj' 2))) (PreservesKernel.iso F (S.map' 3 4)) (by
      apply (cancel_epi (F.map (cokernel.π (S.map' 0 1)))).1
      have hmap : F.map (cokernel.π (S.map' 0 1)) ≫ F.map ((compressed S hS).f) =
          F.map (S.map' 1 2) :=
        (F.map_comp (cokernel.π (S.map' 0 1)) (compressed S hS).f).symm.trans
          (congrArg (Functor.map F) (π_comp_f S hS))
      have hleft : F.map (cokernel.π (S.map' 0 1)) ≫
          ((PreservesCokernel.iso F (S.map' 0 1)).hom ≫
            (compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS)).f) =
          F.map (S.map' 1 2) := by
        rw [PreservesCokernel.π_iso_hom_assoc]
        let T : ComposableArrows D 4 := (F.mapComposableArrows 4).obj S
        have hT : T.IsComplex := mappedIsComplex F S hS
        change cokernel.π (T.map' 0 1) ≫ (compressed T hT).f = F.map (S.map' 1 2)
        have h₁₂ : T.map' 1 2 = F.map (S.map' 1 2) := rfl
        exact Eq.trans (π_comp_f T hT) h₁₂
      have hright : F.map (cokernel.π (S.map' 0 1)) ≫
          (((compressed S hS).map F).f ≫ (Iso.refl (F.obj (S.obj' 2))).hom) =
          F.map (S.map' 1 2) := by
        let f : F.obj (cokernel (S.map' 0 1)) ⟶ F.obj (S.obj' 2) := F.map ((compressed S hS).f)
        change F.map (cokernel.π (S.map' 0 1)) ≫ (f ≫ 𝟙 _) = F.map (S.map' 1 2)
        exact Eq.trans
          (congrArg (fun g : F.obj (cokernel (S.map' 0 1)) ⟶ F.obj (S.obj' 2) =>
            F.map (cokernel.π (S.map' 0 1)) ≫ g) (Category.comp_id f)) hmap
      exact hleft.trans hright.symm) (by
      apply (cancel_mono (kernel.ι (F.map (S.map' 3 4)))).1
      have hmap : F.map ((compressed S hS).g) ≫ F.map (kernel.ι (S.map' 3 4)) =
          F.map (S.map' 2 3) :=
        (F.map_comp (compressed S hS).g (kernel.ι (S.map' 3 4))).symm.trans
          (congrArg (Functor.map F) (g_comp_ι S hS))
      have hleft : ((Iso.refl (F.obj (S.obj' 2))).hom ≫
          (compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS)).g) ≫
          kernel.ι (F.map (S.map' 3 4)) = F.map (S.map' 2 3) := by
        rw [Iso.refl_hom, Category.id_comp]
        let T : ComposableArrows D 4 := (F.mapComposableArrows 4).obj S
        have hT : T.IsComplex := mappedIsComplex F S hS
        change (compressed T hT).g ≫ kernel.ι (T.map' 3 4) = F.map (S.map' 2 3)
        have h₂₃ : T.map' 2 3 = F.map (S.map' 2 3) := rfl
        exact Eq.trans (g_comp_ι T hT) h₂₃
      have hright : (((compressed S hS).map F).g ≫
          (PreservesKernel.iso F (S.map' 3 4)).hom) ≫ kernel.ι (F.map (S.map' 3 4)) =
          F.map (S.map' 2 3) := by
        simpa only [ShortComplex.map_g, Category.assoc, PreservesKernel.iso_hom,
          kernelComparison_comp_ι] using hmap
      exact hleft.trans hright.symm)

private theorem mapFunctorIso_hom_τ₁ :
    (mapFunctorIso F S hS).hom.τ₁ = (PreservesCokernel.iso F (S.map' 0 1)).hom := by
  simp only [mapFunctorIso, ShortComplex.isoMk_hom_τ₁]

private theorem mapFunctorIso_hom_τ₃ :
    (mapFunctorIso F S hS).hom.τ₃ = (PreservesKernel.iso F (S.map' 3 4)).hom := by
  simp only [mapFunctorIso, ShortComplex.isoMk_hom_τ₃]

/-- The middle comparison retains the identity of the mapped original object. -/
theorem mapFunctorIso_middle :
    (mapFunctorIso F S hS).hom.τ₂ = 𝟙 (F.obj (S.obj' 2)) := by
  simp only [mapFunctorIso, ShortComplex.isoMk_hom_τ₂, Iso.refl_hom]

/-- The first cokernel projection commutes with the coefficient comparison. -/
@[reassoc]
theorem mapFunctorIso_π :
    F.map (cokernel.π (S.map' 0 1)) ≫ (mapFunctorIso F S hS).hom.τ₁ =
      cokernel.π (F.map (S.map' 0 1)) := by
  rw [mapFunctorIso_hom_τ₁, PreservesCokernel.π_iso_hom]

/-- The last kernel inclusion commutes with the coefficient comparison. -/
@[reassoc]
theorem mapFunctorIso_ι :
    (mapFunctorIso F S hS).hom.τ₃ ≫ kernel.ι (F.map (S.map' 3 4)) =
      F.map (kernel.ι (S.map' 3 4)) := by
  rw [mapFunctorIso_hom_τ₃, PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {S} {T : ComposableArrows C 4}

/-- Exact coefficient transport commutes with native graded-window maps,
including their four independent endpoint components. -/
theorem mapFunctorIso_naturality (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    F.mapShortComplex.map (map φ hS hT) ≫ (mapFunctorIso F T hT).hom =
      (mapFunctorIso F S hS).hom ≫
        map ((F.mapComposableArrows 4).map φ) (mappedIsComplex F S hS) (mappedIsComplex F T hT) := by
  apply Hom.ext
  · simp only [ShortComplex.comp_τ₁, Functor.mapShortComplex_map_τ₁, mapFunctorIso_hom_τ₁]
    exact (preservesCokernelIso_comp_cokernelMap (f := T.map' 0 1) (G := F)
      (S.map' 0 1) (app' φ 1) (app' φ 0) (naturality' φ 0 1).symm).symm
  · simp only [ShortComplex.comp_τ₂, Functor.mapShortComplex_map_τ₂, mapFunctorIso_middle]
    change F.map (app' φ 2) ≫ 𝟙 (F.obj (T.obj' 2)) =
      𝟙 (F.obj (S.obj' 2)) ≫ F.map (app' φ 2)
    exact (Category.comp_id (F.map (app' φ 2))).trans (Category.id_comp (F.map (app' φ 2))).symm
  · simp only [ShortComplex.comp_τ₃, Functor.mapShortComplex_map_τ₃,
      mapFunctorIso_hom_τ₃, PreservesKernel.iso_hom]
    exact (kernelComparison_comp_kernel_map (f := S.map' 3 4) (G := F)
      (T.map' 3 4) (app' φ 3) (app' φ 4) (naturality' φ 3 4)).symm

/-- Original exactness of the graded window gives short exactness of its
coefficient-image compression through the canonical comparison. -/
theorem shortExact_mapped (S : ComposableArrows C 4) (hS : S.IsComplex) (hE : S.Exact) :
    (compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS)).ShortExact :=
  ShortComplex.shortExact_of_iso (mapFunctorIso F S hS)
    ((shortExact S hS hE).map_of_exact F)

/-- Exact coefficient transport of compressed indexed windows is a natural
isomorphism with the compression of the same mapped native windows. -/
def mapFunctorDiagramIso {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    diagram W hW ⋙ F.mapShortComplex ≅
      diagram (W ⋙ F.mapComposableArrows 4) (fun j => mappedIsComplex F (W.obj j) (hW j)) :=
  NatIso.ofComponents (fun j => mapFunctorIso F (W.obj j) (hW j))
    (fun {j k} f => mapFunctorIso_naturality F (W.map f) (hW j) (hW k))

/-- The exact coefficient comparison is natural for transformations of
graded window diagrams, retaining every original endpoint component. -/
theorem mapFunctorDiagramIso_naturality {J : Type uJ} [Category.{vJ} J]
    {W V : J ⥤ ComposableArrows C 4} (α : W ⟶ V)
    (hW : ∀ j, (W.obj j).IsComplex) (hV : ∀ j, (V.obj j).IsComplex) :
    Functor.whiskerRight (diagramMap α hW hV) F.mapShortComplex ≫
        (mapFunctorDiagramIso F V hV).hom =
      (mapFunctorDiagramIso F W hW).hom ≫
        diagramMap (Functor.whiskerRight α (F.mapComposableArrows 4))
          (fun j => mappedIsComplex F (W.obj j) (hW j))
          (fun j => mappedIsComplex F (V.obj j) (hV j)) := by
  apply NatTrans.ext
  funext j
  exact mapFunctorIso_naturality F (α.app j) (hW j) (hV j)

/-- The coefficient comparison on a cyclic window is the existing cyclic
compression comparison, retaining both canonical outer charts. -/
theorem mapFunctorIso_cyclic_eq {X Y : C} (i : X ⟶ X) (j : X ⟶ Y) (k : Y ⟶ X)
    (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0) :
    mapFunctorIso F (mk₄ i j k i) (cyclicIsComplex i j k hij hjk hki) =
      CyclicCompression.mapFunctorIso F i j k hij hjk hki := rfl

end CategoryTheory.ShortComplex.ExactWindowCompression

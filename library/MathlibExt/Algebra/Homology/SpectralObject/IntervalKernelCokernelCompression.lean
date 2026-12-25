/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactWindowCompressionFunctor
public import Mathlib.Algebra.Homology.SpectralObject.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.Tactic.FinCases

/-!
# Kernel and cokernel compression of graded interval triangles

The original interval sequence of a spectral object gives a short exact
sequence from the cokernel of `H^n₀(f) ⟶ H^n₀(fg)` to `H^n₀(g)` and then
to the kernel of `H^n₁(f) ⟶ H^n₁(fg)`, where `n₀ + 1 = n₁`.
All three exactness proofs come from the spectral object's native interval
triangles.

These sequences are functorial in the indexing triangles and natural in
maps of spectral objects. Exact additive coefficient transport retains
their original kernel/cokernel maps and connecting component.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uI vI

namespace CategoryTheory.Abelian.SpectralObject.IntervalCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Category.{vI} I]
  (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁)

/-- The native six-term interval sequence as a chain of functors on the
original category of indexing triangles. -/
def sequenceChain (X : SpectralObject C I) :
    ComposableArrows (ComposableArrows I 2 ⥤ C) 5 :=
  mk₅
    (Functor.whiskerRight (mapFunctorArrows I 0 1 0 2 2) (X.H n₀))
    (Functor.whiskerRight (mapFunctorArrows I 0 2 1 2 2) (X.H n₀))
    (X.δ' n₀ n₁ hn)
    (Functor.whiskerRight (mapFunctorArrows I 0 1 0 2 2) (X.H n₁))
    (Functor.whiskerRight (mapFunctorArrows I 0 2 1 2 2) (X.H n₁))

/-- Flipping the original chain packages its six-term sequences over
arbitrary indexing triangles. -/
def sequenceDiagram (X : SpectralObject C I) :
    ComposableArrows I 2 ⥤ ComposableArrows C 5 :=
  (sequenceChain n₀ n₁ hn X).flip

/-- Exactness of the indexed original sequence follows from the native
three interval exactness fields, with their original degrees. -/
theorem sequenceDiagram_exact (X : SpectralObject C I) (T : ComposableArrows I 2) :
    ((sequenceDiagram n₀ n₁ hn X).obj T).Exact := by
  obtain ⟨i, j, k, f, g, rfl⟩ := mk₂_surjective T
  let W : ComposableArrows C 5 := (sequenceDiagram n₀ n₁ hn X).obj (mk₂ f g)
  let A : ComposableArrows C 5 := X.composableArrows₅ f g (f ≫ g) rfl n₀ n₁ hn
  have chart : W = A := by
    have identity_eq {P Q : C} (u : P ⟶ Q) : u = 𝟙 P ≫ u ≫ 𝟙 Q :=
      ((Category.id_comp (u ≫ 𝟙 Q)).trans (Category.comp_id u)).symm
    refine ComposableArrows.ext₅ (f := W) (g := A) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · change A.map' 0 1 = 𝟙 (A.obj' 0) ≫ A.map' 0 1 ≫ 𝟙 (A.obj' 1)
      exact identity_eq (A.map' 0 1)
    · change A.map' 1 2 = 𝟙 (A.obj' 1) ≫ A.map' 1 2 ≫ 𝟙 (A.obj' 2)
      exact identity_eq (A.map' 1 2)
    · change A.map' 2 3 = 𝟙 (A.obj' 2) ≫ A.map' 2 3 ≫ 𝟙 (A.obj' 3)
      exact identity_eq (A.map' 2 3)
    · change A.map' 3 4 = 𝟙 (A.obj' 3) ≫ A.map' 3 4 ≫ 𝟙 (A.obj' 4)
      exact identity_eq (A.map' 3 4)
    · change A.map' 4 5 = 𝟙 (A.obj' 4) ≫ A.map' 4 5 ≫ 𝟙 (A.obj' 5)
      exact identity_eq (A.map' 4 5)
  change W.Exact
  exact chart.symm ▸ X.composableArrows₅_exact f g (f ≫ g) rfl n₀ n₁ hn

/-- The connecting natural transformations commute with the original map
of spectral objects over the entire category of indexing triangles. -/
theorem comm_δ' {X Y : SpectralObject C I} (φ : X ⟶ Y) :
    X.δ' n₀ n₁ hn ≫ Functor.whiskerLeft (functorArrows I 0 1 2) (φ.hom n₁) =
      Functor.whiskerLeft (functorArrows I 1 2 2) (φ.hom n₀) ≫ Y.δ' n₀ n₁ hn := by
  apply NatTrans.ext
  funext T
  obtain ⟨i, j, k, f, g, rfl⟩ := mk₂_surjective T
  exact φ.comm n₀ n₁ hn f g

/-- The six original graded components of a spectral-object map induce
a natural transformation of its native interval sequences. -/
def sequenceDiagramMap {X Y : SpectralObject C I} (φ : X ⟶ Y) :
    sequenceDiagram n₀ n₁ hn X ⟶ sequenceDiagram n₀ n₁ hn Y :=
  (CategoryTheory.flipFunctor (Fin 6) (ComposableArrows I 2) C).map
    (homMk₅
      (Functor.whiskerLeft (functorArrows I 0 1 2) (φ.hom n₀))
      (Functor.whiskerLeft (functorArrows I 0 2 2) (φ.hom n₀))
      (Functor.whiskerLeft (functorArrows I 1 2 2) (φ.hom n₀))
      (Functor.whiskerLeft (functorArrows I 0 1 2) (φ.hom n₁))
      (Functor.whiskerLeft (functorArrows I 0 2 2) (φ.hom n₁))
      (Functor.whiskerLeft (functorArrows I 1 2 2) (φ.hom n₁))
      (by
        apply NatTrans.ext
        funext T
        exact (φ.hom n₀).naturality ((mapFunctorArrows I 0 1 0 2 2).app T))
      (by
        apply NatTrans.ext
        funext T
        exact (φ.hom n₀).naturality ((mapFunctorArrows I 0 2 1 2 2).app T))
      (comm_δ' n₀ n₁ hn φ)
      (by
        apply NatTrans.ext
        funext T
        exact (φ.hom n₁).naturality ((mapFunctorArrows I 0 1 0 2 2).app T))
      (by
        apply NatTrans.ext
        funext T
        exact (φ.hom n₁).naturality ((mapFunctorArrows I 0 2 1 2 2).app T)) :
      sequenceChain n₀ n₁ hn X ⟶ sequenceChain n₀ n₁ hn Y)

/-- The original graded sequence transformation preserves identity
spectral-object maps in every triangle and at every graded object. -/
@[simp]
theorem sequenceDiagramMap_id (X : SpectralObject C I) :
    sequenceDiagramMap n₀ n₁ hn (𝟙 X) = 𝟙 (sequenceDiagram n₀ n₁ hn X) := by
  apply NatTrans.ext
  funext T
  apply NatTrans.ext
  funext i
  fin_cases i <;> rfl

/-- The original graded sequence transformation preserves composition
of spectral-object maps in every indexing triangle. -/
@[reassoc]
theorem sequenceDiagramMap_comp {X Y Z : SpectralObject C I} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    sequenceDiagramMap n₀ n₁ hn (φ ≫ ψ) =
      sequenceDiagramMap n₀ n₁ hn φ ≫ sequenceDiagramMap n₀ n₁ hn ψ := by
  apply NatTrans.ext
  funext T
  apply NatTrans.ext
  funext i
  fin_cases i <;> rfl

/-- The first five graded objects retain the actual four-arrow window
around `H^n₀(g)` in every original interval triangle. -/
def windowDiagram (X : SpectralObject C I) :
    ComposableArrows I 2 ⥤ ComposableArrows C 4 :=
  sequenceDiagram n₀ n₁ hn X ⋙ natAddLEFunctor (by decide : 0 + 4 ≤ 5)

/-- The original exact six-term sequence supplies exactness of its
four-arrow graded window by native interval restriction. -/
theorem windowDiagram_exact (X : SpectralObject C I) (T : ComposableArrows I 2) :
    ((windowDiagram n₀ n₁ hn X).obj T).Exact :=
  natAddLEFunctor_obj_exact (by decide : 0 + 4 ≤ 5)
    (sequenceDiagram_exact n₀ n₁ hn X T)

/-- Compress the actual graded interval windows over their original
indexing triangles, keeping the distinct degree-`n₀` and degree-`n₁` outer maps. -/
def compressionDiagram (X : SpectralObject C I) : ComposableArrows I 2 ⥤ ShortComplex C :=
  ShortComplex.ExactWindowCompression.diagram (windowDiagram n₀ n₁ hn X)
    (fun T => (windowDiagram_exact n₀ n₁ hn X T).toIsComplex)

/-- Every original interval triangle gives a short exact compressed row. -/
theorem compressionDiagram_shortExact (X : SpectralObject C I) (T : ComposableArrows I 2) :
    ((compressionDiagram n₀ n₁ hn X).obj T).ShortExact :=
  ShortComplex.ExactWindowCompression.shortExact ((windowDiagram n₀ n₁ hn X).obj T)
    (windowDiagram_exact n₀ n₁ hn X T).toIsComplex (windowDiagram_exact n₀ n₁ hn X T)

/-- Actual maps of spectral objects induce their graded compressed
transformations through the native original six-term sequence maps. -/
def compressionDiagramMap {X Y : SpectralObject C I} (φ : X ⟶ Y) :
    compressionDiagram n₀ n₁ hn X ⟶ compressionDiagram n₀ n₁ hn Y :=
  ShortComplex.ExactWindowCompression.diagramMap
    (Functor.whiskerRight (sequenceDiagramMap n₀ n₁ hn φ)
      (natAddLEFunctor (by decide : 0 + 4 ≤ 5)))
    (fun T => (windowDiagram_exact n₀ n₁ hn X T).toIsComplex)
    (fun T => (windowDiagram_exact n₀ n₁ hn Y T).toIsComplex)

/-- The compressed graded transformation retains the identity of the
original spectral object. -/
@[simp]
theorem compressionDiagramMap_id (X : SpectralObject C I) :
    compressionDiagramMap n₀ n₁ hn (𝟙 X) = 𝟙 (compressionDiagram n₀ n₁ hn X) := by
  apply NatTrans.ext
  funext T
  change ShortComplex.ExactWindowCompression.map
    ((natAddLEFunctor (by decide : 0 + 4 ≤ 5)).map
      ((sequenceDiagramMap n₀ n₁ hn (𝟙 X)).app T)) _ _ = 𝟙 _
  rw [sequenceDiagramMap_id, NatTrans.id_app, Functor.map_id]
  exact ShortComplex.ExactWindowCompression.map_id _

/-- The compressed graded transformation retains composition of the
original spectral-object maps. -/
@[reassoc]
theorem compressionDiagramMap_comp {X Y Z : SpectralObject C I} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    compressionDiagramMap n₀ n₁ hn (φ ≫ ψ) =
      compressionDiagramMap n₀ n₁ hn φ ≫ compressionDiagramMap n₀ n₁ hn ψ := by
  apply NatTrans.ext
  funext T
  change ShortComplex.ExactWindowCompression.map
    ((natAddLEFunctor (by decide : 0 + 4 ≤ 5)).map
      ((sequenceDiagramMap n₀ n₁ hn (φ ≫ ψ)).app T)) _ _ =
    ShortComplex.ExactWindowCompression.map
      ((natAddLEFunctor (by decide : 0 + 4 ≤ 5)).map
        ((sequenceDiagramMap n₀ n₁ hn φ).app T)) _ _ ≫
    ShortComplex.ExactWindowCompression.map
      ((natAddLEFunctor (by decide : 0 + 4 ≤ 5)).map
        ((sequenceDiagramMap n₀ n₁ hn ψ).app T)) _ _
  rw [sequenceDiagramMap_comp, NatTrans.comp_app, Functor.map_comp]
  exact (ShortComplex.ExactWindowCompression.map_comp _ _ _ _ _).symm

/-- Graded interval compression is a functor on the original category
of spectral objects, valued in diagrams over their indexing triangles. -/
def compressionFunctor : SpectralObject C I ⥤ (ComposableArrows I 2 ⥤ ShortComplex C) where
  obj X := compressionDiagram n₀ n₁ hn X
  map φ := compressionDiagramMap n₀ n₁ hn φ
  map_id X := compressionDiagramMap_id n₀ n₁ hn X
  map_comp φ ψ := compressionDiagramMap_comp n₀ n₁ hn φ ψ

variable {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (X : SpectralObject C I)

/-- The compressed row of an individual interval triangle uses the
original five graded objects in its long exact sequence. -/
def intervalCompressed : ShortComplex C := (compressionDiagram n₀ n₁ hn X).obj (mk₂ f g)

/-- The individual interval compression is short exact by the original
spectral-object exactness fields, without a new caller-supplied proof. -/
theorem intervalCompressed_shortExact : (intervalCompressed n₀ n₁ hn f g X).ShortExact :=
  compressionDiagram_shortExact n₀ n₁ hn X (mk₂ f g)

/-- The first cokernel projection recovers the original interval quotient map. -/
@[reassoc]
theorem intervalCompressed_π :
    cokernel.π ((X.H n₀).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) ≫
      (intervalCompressed n₀ n₁ hn f g X).f =
    (X.H n₀).map (twoδ₁Toδ₀ f g (f ≫ g) rfl) := by
  let A : ComposableArrows C 4 := (windowDiagram n₀ n₁ hn X).obj (mk₂ f g)
  have hA : A.IsComplex := (windowDiagram_exact n₀ n₁ hn X (mk₂ f g)).toIsComplex
  change cokernel.π (A.map' 0 1) ≫ (ShortComplex.ExactWindowCompression.compressed A hA).f =
    (X.H n₀).map (twoδ₁Toδ₀ f g (f ≫ g) rfl)
  have h₁₂ : A.map' 1 2 = (X.H n₀).map (twoδ₁Toδ₀ f g (f ≫ g) rfl) := rfl
  exact Eq.trans (ShortComplex.ExactWindowCompression.π_comp_f A hA) h₁₂

/-- The last kernel inclusion recovers the original graded connecting map. -/
@[reassoc]
theorem intervalCompressed_ι : (intervalCompressed n₀ n₁ hn f g X).g ≫
    kernel.ι ((X.H n₁).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) = X.δ f g n₀ n₁ hn := by
  let A : ComposableArrows C 4 := (windowDiagram n₀ n₁ hn X).obj (mk₂ f g)
  have hA : A.IsComplex := (windowDiagram_exact n₀ n₁ hn X (mk₂ f g)).toIsComplex
  change (ShortComplex.ExactWindowCompression.compressed A hA).g ≫ kernel.ι (A.map' 3 4) =
    X.δ f g n₀ n₁ hn
  have h₂₃ : A.map' 2 3 = X.δ f g n₀ n₁ hn := rfl
  exact Eq.trans (ShortComplex.ExactWindowCompression.g_comp_ι A hA) h₂₃

include hn in
/-- The original four surrounding graded comparison conditions imply
invertibility on `H^n₀(g)` by compression of the actual interval triangles. -/
theorem isIso_interval_middle_of_component_conditions {Y : SpectralObject C I} (φ : X ⟶ Y)
    [Epi ((φ.hom n₀).app (mk₁ f))] [IsIso ((φ.hom n₀).app (mk₁ (f ≫ g)))]
    [IsIso ((φ.hom n₁).app (mk₁ f))] [Mono ((φ.hom n₁).app (mk₁ (f ≫ g)))] :
    IsIso ((φ.hom n₀).app (mk₁ g)) := by
  let S := (windowDiagram n₀ n₁ hn X).obj (mk₂ f g)
  let T := (windowDiagram n₀ n₁ hn Y).obj (mk₂ f g)
  let u : S ⟶ T := (Functor.whiskerRight (sequenceDiagramMap n₀ n₁ hn φ)
    (natAddLEFunctor (by decide : 0 + 4 ≤ 5))).app (mk₂ f g)
  letI : Epi (app' u 0) := by
    change Epi ((φ.hom n₀).app (mk₁ f))
    infer_instance
  letI : IsIso (app' u 1) := by
    change IsIso ((φ.hom n₀).app (mk₁ (f ≫ g)))
    infer_instance
  letI : IsIso (app' u 3) := by
    change IsIso ((φ.hom n₁).app (mk₁ f))
    infer_instance
  letI : Mono (app' u 4) := by
    change Mono ((φ.hom n₁).app (mk₁ (f ≫ g)))
    infer_instance
  change IsIso (app' u 2)
  exact ShortComplex.ExactWindowCompression.isIso_middle_of_component_conditions u
    (windowDiagram_exact n₀ n₁ hn X (mk₂ f g)).toIsComplex
    (windowDiagram_exact n₀ n₁ hn Y (mk₂ f g)).toIsComplex
    (windowDiagram_exact n₀ n₁ hn X (mk₂ f g))
    (windowDiagram_exact n₀ n₁ hn Y (mk₂ f g))

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact coefficient transport of the native graded interval windows
commutes with their compression over the same indexing triangles. -/
def mapFunctorDiagramIso :
    compressionDiagram n₀ n₁ hn X ⋙ F.mapShortComplex ≅
      ShortComplex.ExactWindowCompression.diagram
        (windowDiagram n₀ n₁ hn X ⋙ F.mapComposableArrows 4)
        (fun T => ShortComplex.ExactWindowCompression.mappedIsComplex F _
          (windowDiagram_exact n₀ n₁ hn X T).toIsComplex) :=
  ShortComplex.ExactWindowCompression.mapFunctorDiagramIso F
    (windowDiagram n₀ n₁ hn X)
    (fun T => (windowDiagram_exact n₀ n₁ hn X T).toIsComplex)

/-- Exact coefficient transport of the compressed original interval
triangles commutes with actual spectral-object maps. -/
theorem mapFunctorDiagramIso_naturality {Y : SpectralObject C I} (φ : X ⟶ Y) :
    Functor.whiskerRight (compressionDiagramMap n₀ n₁ hn φ) F.mapShortComplex ≫
        (mapFunctorDiagramIso n₀ n₁ hn Y F).hom =
      (mapFunctorDiagramIso n₀ n₁ hn X F).hom ≫
        ShortComplex.ExactWindowCompression.diagramMap
          (Functor.whiskerRight (Functor.whiskerRight (sequenceDiagramMap n₀ n₁ hn φ)
            (natAddLEFunctor (by decide : 0 + 4 ≤ 5))) (F.mapComposableArrows 4))
          (fun T => ShortComplex.ExactWindowCompression.mappedIsComplex F _
            (windowDiagram_exact n₀ n₁ hn X T).toIsComplex)
          (fun T => ShortComplex.ExactWindowCompression.mappedIsComplex F _
            (windowDiagram_exact n₀ n₁ hn Y T).toIsComplex) :=
  ShortComplex.ExactWindowCompression.mapFunctorDiagramIso_naturality F
    (Functor.whiskerRight (sequenceDiagramMap n₀ n₁ hn φ)
      (natAddLEFunctor (by decide : 0 + 4 ≤ 5)))
    (fun T => (windowDiagram_exact n₀ n₁ hn X T).toIsComplex)
    (fun T => (windowDiagram_exact n₀ n₁ hn Y T).toIsComplex)

end CategoryTheory.Abelian.SpectralObject.IntervalCompression

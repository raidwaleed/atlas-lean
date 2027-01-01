/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompression
public import MathlibExt.Algebra.Homology.ShortComplex.ExactSequence
meta import Lean.Elab.Tactic.Omega

/-!
# Compression of graded exact windows

For a four-arrow complex `A₀ ⟶ A₁ ⟶ E ⟶ A₂ ⟶ A₃`, the canonical
compression is `cokernel(A₀ ⟶ A₁) ⟶ E ⟶ kernel(A₂ ⟶ A₃)`.
Exactness of the original three consecutive pairs makes it short exact.
The two outer maps and all five objects may be different, as occurs in
graded exact couples and interval triangles.

The construction is natural for native maps of composable arrows and for
arbitrary indexed diagrams of these windows. The cyclic specialization is
the original cyclic compression.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v uJ vJ

namespace CategoryTheory.ShortComplex.ExactWindowCompression

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ComposableArrows C 4) (hS : S.IsComplex)

/-- Compress the native five-object window using the original first cokernel,
last kernel and two middle maps. -/
@[implicit_reducible]
def compressed : ShortComplex C :=
  ComposableArrows.middleKernelCokernelSequence S hS

/-- The compressed first map recovers the original second arrow after
precomposition by the first-arrow cokernel projection. -/
@[reassoc]
theorem π_comp_f : cokernel.π (S.map' 0 1) ≫ (compressed S hS).f = S.map' 1 2 :=
  ComposableArrows.middleKernelCokernelSequence_π_f S hS

/-- The compressed second map recovers the original third arrow after
postcomposition by the last-arrow kernel inclusion. -/
@[reassoc]
theorem g_comp_ι : (compressed S hS).g ≫ kernel.ι (S.map' 3 4) = S.map' 2 3 :=
  ComposableArrows.middleKernelCokernelSequence_g_ι S hS

/-- Original exactness at all three interior objects gives short exactness
of the compressed window. -/
theorem shortExact (hE : S.Exact) : (compressed S hS).ShortExact :=
  ComposableArrows.middleKernelCokernelSequence_shortExact S hE

variable {S} {T : ComposableArrows C 4}

/-- A native window map induces the original middle component and the
kernel/cokernel maps with their four independent endpoint components. -/
def map (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    compressed S hS ⟶ compressed T hT :=
  ComposableArrows.middleKernelCokernelSequenceMap φ hS hT

/-- The left comparison retains the original first-arrow cokernel square. -/
@[reassoc]
theorem π_comp_map_τ₁ (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    cokernel.π (S.map' 0 1) ≫ (map φ hS hT).τ₁ = app' φ 1 ≫ cokernel.π (T.map' 0 1) :=
  ComposableArrows.middleKernelCokernelSequenceMap_π φ hS hT

/-- The right comparison retains the original last-arrow kernel square. -/
@[reassoc]
theorem map_τ₃_comp_ι (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    (map φ hS hT).τ₃ ≫ kernel.ι (T.map' 3 4) = kernel.ι (S.map' 3 4) ≫ app' φ 3 :=
  ComposableArrows.middleKernelCokernelSequenceMap_ι φ hS hT

/-- Compression preserves identity maps of the original windows. -/
@[simp]
theorem map_id (hS : S.IsComplex) : map (𝟙 S) hS hS = 𝟙 (compressed S hS) :=
  ComposableArrows.middleKernelCokernelSequenceMap_id hS

/-- Compression preserves composition of native window maps. -/
@[reassoc]
theorem map_comp {U : ComposableArrows C 4} (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.IsComplex) (hT : T.IsComplex) (hU : U.IsComplex) :
    map φ hS hT ≫ map ψ hT hU = map (φ ≫ ψ) hS hU :=
  (ComposableArrows.middleKernelCokernelSequenceMap_comp φ ψ hS hT hU).symm

/-- Isomorphisms on the induced first cokernel and last kernel comparisons
force an isomorphism on the original middle graded component. -/
theorem isIso_middle_of_isIso_outer (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex)
    (hES : S.Exact) (hET : T.Exact)
    [IsIso (cokernel.map (S.map' 0 1) (T.map' 0 1)
      (app' φ 0) (app' φ 1) (naturality' φ 0 1).symm)]
    [IsIso (kernel.map (S.map' 3 4) (T.map' 3 4)
      (app' φ 3) (app' φ 4) (naturality' φ 3 4))] : IsIso (app' φ 2) := by
  let m := map φ hS hT
  have : IsIso m.τ₁ := by
    change IsIso (cokernel.map (S.map' 0 1) (T.map' 0 1)
      (app' φ 0) (app' φ 1) (naturality' φ 0 1).symm)
    infer_instance
  have : IsIso m.τ₃ := by
    change IsIso (kernel.map (S.map' 3 4) (T.map' 3 4)
      (app' φ 3) (app' φ 4) (naturality' φ 3 4))
    infer_instance
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ m
    (shortExact S hS hES) (shortExact T hT hET)

/-- The four original surrounding component conditions give the middle
isomorphism through the native cokernel and kernel comparisons. -/
theorem isIso_middle_of_component_conditions (φ : S ⟶ T)
    (hS : S.IsComplex) (hT : T.IsComplex) (hES : S.Exact) (hET : T.Exact)
    [Epi (app' φ 0)] [IsIso (app' φ 1)] [IsIso (app' φ 3)] [Mono (app' φ 4)] :
    IsIso (app' φ 2) := by
  have : IsIso (cokernel.map (S.map' 0 1) (T.map' 0 1)
      (app' φ 0) (app' φ 1) (naturality' φ 0 1).symm) := inferInstance
  have : IsIso (kernel.map (S.map' 3 4) (T.map' 3 4)
      (app' φ 3) (app' φ 4) (naturality' φ 3 4)) := inferInstance
  exact isIso_middle_of_isIso_outer φ hS hT hES hET

/-- Compression is a functor on any indexed family of native complex windows. -/
def diagram {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) : J ⥤ ShortComplex C where
  obj j := compressed (W.obj j) (hW j)
  map f := map (W.map f) (hW _) (hW _)
  map_id j := by
    rw [W.map_id]
    exact map_id (hW j)
  map_comp f g := by
    rw [W.map_comp]
    exact (map_comp (W.map f) (W.map g) (hW _) (hW _) (hW _)).symm

/-- A transformation of indexed native windows gives their actual compressed
transformation, retaining all original graded endpoint maps. -/
def diagramMap {J : Type uJ} [Category.{vJ} J]
    {W V : J ⥤ ComposableArrows C 4} (α : W ⟶ V)
    (hW : ∀ j, (W.obj j).IsComplex) (hV : ∀ j, (V.obj j).IsComplex) :
    diagram W hW ⟶ diagram V hV where
  app j := map (α.app j) (hW j) (hV j)
  naturality {j k} f := by
    change map (W.map f) (hW j) (hW k) ≫ map (α.app k) (hW k) (hV k) =
      map (α.app j) (hW j) (hV j) ≫ map (V.map f) (hV j) (hV k)
    exact Eq.trans (map_comp (W.map f) (α.app k) (hW j) (hW k) (hV k))
      (Eq.trans
        (congrArg (fun g : W.obj j ⟶ V.obj k => map g (hW j) (hV k)) (α.naturality f))
        (map_comp (α.app j) (V.map f) (hW j) (hV j) (hV k)).symm)

/-- Compressed transformations retain identity maps of the original
indexed windows. -/
@[simp]
theorem diagramMap_id {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    diagramMap (𝟙 W) hW hW = 𝟙 (diagram W hW) := by
  apply NatTrans.ext
  funext j
  exact map_id (hW j)

/-- Compressed transformations retain composition of the original
indexed window maps. -/
@[reassoc]
theorem diagramMap_comp {J : Type uJ} [Category.{vJ} J]
    {W V U : J ⥤ ComposableArrows C 4} (α : W ⟶ V) (β : V ⟶ U)
    (hW : ∀ j, (W.obj j).IsComplex) (hV : ∀ j, (V.obj j).IsComplex)
    (hU : ∀ j, (U.obj j).IsComplex) :
    diagramMap α hW hV ≫ diagramMap β hV hU = diagramMap (α ≫ β) hW hU := by
  apply NatTrans.ext
  funext j
  exact map_comp (α.app j) (β.app j) (hW j) (hV j) (hU j)

/-- Each original exact indexed window yields a short exact compressed row. -/
theorem diagram_shortExact {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex)
    (hE : ∀ j, (W.obj j).Exact) (j : J) : ((diagram W hW).obj j).ShortExact :=
  shortExact (W.obj j) (hW j) (hE j)

/-- Extract and compress any original four-arrow window in a finite exact
sequence. Its graded position is the supplied starting index. -/
def atWindow {n : ℕ} (S : ComposableArrows C n) (hS : S.Exact)
    (a : ℕ) (ha : a + 4 ≤ n) : ShortComplex C :=
  compressed ((natAddLEFunctor ha).obj S)
    (natAddLEFunctor_obj_exact ha hS).toIsComplex

/-- Each extracted graded window is short exact by the native restriction
of the original sequence's exactness. -/
theorem atWindow_shortExact {n : ℕ} (S : ComposableArrows C n) (hS : S.Exact)
    (a : ℕ) (ha : a + 4 ≤ n) : (atWindow S hS a ha).ShortExact :=
  shortExact _ _ (natAddLEFunctor_obj_exact ha hS)

/-- A native map of finite exact sequences induces the actual compressed
map at any common graded window position. -/
def atWindowMap {n : ℕ} {S T : ComposableArrows C n} (φ : S ⟶ T)
    (hS : S.Exact) (hT : T.Exact) (a : ℕ) (ha : a + 4 ≤ n) :
    atWindow S hS a ha ⟶ atWindow T hT a ha :=
  map ((natAddLEFunctor ha).map φ)
    (natAddLEFunctor_obj_exact ha hS).toIsComplex
    (natAddLEFunctor_obj_exact ha hT).toIsComplex

/-- The cyclic data form a native four-arrow complex from their original
three zero compositions. -/
def cyclicIsComplex {D E : C} (i : D ⟶ D) (j : D ⟶ E) (k : E ⟶ D)
    (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0) :
    (mk₄ i j k i).IsComplex where
  zero r hr := by
    have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h with rfl | rfl | rfl
    · change i ≫ j = 0
      exact hij
    · change j ≫ k = 0
      exact hjk
    · change k ≫ i = 0
      exact hki

/-- When both outer arrows are the same endomorphism, the graded-window
compression is the original cyclic compression, with unchanged maps. -/
theorem compressed_cyclic_eq {D E : C} (i : D ⟶ D) (j : D ⟶ E) (k : E ⟶ D)
    (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0) :
    compressed (mk₄ i j k i) (cyclicIsComplex i j k hij hjk hki) =
      CyclicCompression.compressed i j k hij hjk hki := rfl

end CategoryTheory.ShortComplex.ExactWindowCompression

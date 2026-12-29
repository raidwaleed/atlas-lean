/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation
public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationEquivalence

/-!
# The groupoid truncation on edges

A map from a simplicial set to the nerve of a category is determined by its values on edges
(`SSet.nerve_hom_ext_of_edges`). We compute the unit `X ⟶ nerve (hoFunctor.obj X)` of the nerve
adjunction on edges, and deduce that the groupoid truncation of a simplicial set sends an edge to
its class in the fundamental groupoid, up to a self-equivalence of the fundamental groupoid
(`groupoidTruncation_edgeEquivalence_app`).

The main result `isRealizationEquiv_groupoidTruncation` is a criterion for the groupoid truncation,
followed by the nerve of a functor, to be a realization equivalence.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace CategoryTheory.Adjunction

variable {C : Type*} {D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}

/-- A morphism `g : L X ⟶ L Y` with `f ≫ η = η ≫ R g` is the image of `f`. -/
theorem map_eq_of_comp_unit (adj : L ⊣ R) {X Y : C} (f : X ⟶ Y) (g : L.obj X ⟶ L.obj Y)
    (h : f ≫ adj.unit.app Y = adj.unit.app X ≫ R.map g) : L.map f = g := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit, ← h]
  exact (adj.unit.naturality f).symm

end CategoryTheory.Adjunction

namespace SSet

/-- Two maps to the nerve of a category which agree on edges are equal. -/
theorem nerve_hom_ext_of_edges {X : SSet.{max u v}} {C : Type u} [Category.{v} C]
    {f g : X ⟶ nerve C} (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  ext n x
  have hf (i j : Fin (n.unop.len + 1)) (hij : i ≤ j) :
      (nerve C).map (SimplexCategory.mkOfLe i j hij).op (f.app n x) =
        (nerve C).map (SimplexCategory.mkOfLe i j hij).op (g.app n x) := by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i j a ↦ ?_
  · exact CategoryTheory.Functor.congr_obj (hf i i le_rfl) (0 : Fin 2)
  · exact CategoryTheory.Functor.hcongr_hom (hf i j (leOfHom a))
      (homOfLE (Fin.zero_le (1 : Fin 2)))

namespace Truncated

open SimplicialObject.Truncated

variable (X : SSet.Truncated.{u} 2)

/-- The functor from the homotopy category to the fundamental groupoid given by the classes of
edges. -/
def edgeClassFunctor : X.HomotopyCategory ⥤ FundamentalGroupoid X :=
  HomotopyCategory.lift (FundamentalGroupoid.mk (X := X)) FundamentalGroupoid.homMk
    FundamentalGroupoid.homMk_id Edge.CompStruct.homMk_comp

variable {X} in
/-- A triangle of edges gives a composition relation in the free groupoid on the homotopy
category. -/
private theorem of_map_homMk_comp {x₀ x₁ x₂ : X _⦋0⦌₂} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
    {e₀₂ : Edge x₀ x₂} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (FreeGroupoid.of X.HomotopyCategory).map (HomotopyCategory.homMk e₀₁) ≫
        (FreeGroupoid.of X.HomotopyCategory).map (HomotopyCategory.homMk e₁₂) =
      (FreeGroupoid.of X.HomotopyCategory).map (HomotopyCategory.homMk e₀₂) :=
  ((FreeGroupoid.of _).map_comp _ _).symm.trans
    (congrArg _ (HomotopyCategory.homMk_comp_homMk h))

/-- Send each edge class to the corresponding arrow in the free groupoid on the homotopy
category. Since `FundamentalGroupoid.homMk` is not exposed, we use `FundamentalGroupoid.desc`
so that `FundamentalGroupoid.desc_map_homMk` computes this action on generators. -/
private def edgeClassInverse : FundamentalGroupoid X ⥤ FreeGroupoid X.HomotopyCategory :=
  FundamentalGroupoid.desc (fun x ↦ FreeGroupoid.mk (HomotopyCategory.mk x))
    (fun e ↦ (FreeGroupoid.of _).map (HomotopyCategory.homMk e)) (by exact of_map_homMk_comp)

private theorem edgeClassFunctor_map_homMk {x y : X _⦋0⦌₂} (e : Edge x y) :
    (edgeClassFunctor X).map (HomotopyCategory.homMk e) = FundamentalGroupoid.homMk e :=
  HomotopyCategory.lift_map_homMk (FundamentalGroupoid.mk (X := X)) FundamentalGroupoid.homMk
    FundamentalGroupoid.homMk_id Edge.CompStruct.homMk_comp e

private theorem edgeClassInverse_map_homMk {x y : X _⦋0⦌₂} (e : Edge x y) :
    (edgeClassInverse X).map (FundamentalGroupoid.homMk e) =
      (FreeGroupoid.of _).map (HomotopyCategory.homMk e) :=
  FundamentalGroupoid.desc_map_homMk (fun x ↦ FreeGroupoid.mk (HomotopyCategory.mk x))
    (fun e ↦ (FreeGroupoid.of _).map (HomotopyCategory.homMk e)) of_map_homMk_comp e

private theorem lift_edgeClassFunctor_map_homMk {x y : X _⦋0⦌₂} (e : Edge x y) :
    (FreeGroupoid.lift (edgeClassFunctor X)).map
      ((FreeGroupoid.of _).map (HomotopyCategory.homMk e)) = FundamentalGroupoid.homMk e :=
  (FreeGroupoid.lift_map_homMk (edgeClassFunctor X) (HomotopyCategory.homMk e)).trans
    (edgeClassFunctor_map_homMk X e)

/-- Following the lifted edge-class functor by its inverse gives the identity on the free
groupoid. -/
private theorem lift_comp_edgeClassInverse :
    FreeGroupoid.lift (edgeClassFunctor X) ⋙ edgeClassInverse X = 𝟭 _ := by
  refine FreeGroupoid.lift_unique' (HomotopyCategory.functor_ext (fun x ↦ rfl) fun x y e ↦ ?_)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (edgeClassInverse X).map (lift_edgeClassFunctor_map_homMk X e)).trans
    (edgeClassInverse_map_homMk X e)

/-- Applying the inverse and then the lifted edge-class functor fixes the fundamental groupoid. -/
private theorem edgeClassInverse_comp_lift :
    edgeClassInverse X ⋙ FreeGroupoid.lift (edgeClassFunctor X) = 𝟭 _ := by
  refine FundamentalGroupoid.functor_ext (fun x ↦ rfl) fun e ↦ ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (FreeGroupoid.lift (edgeClassFunctor X)).map
    (edgeClassInverse_map_homMk X e)).trans (lift_edgeClassFunctor_map_homMk X e)

/-- The free groupoid on the homotopy category is equivalent to the fundamental groupoid through
the classes of edges. -/
private def edgeClassEquivalence : FreeGroupoid X.HomotopyCategory ≌ FundamentalGroupoid X :=
  .mk (FreeGroupoid.lift (edgeClassFunctor X)) (edgeClassInverse X)
    (eqToIso (lift_comp_edgeClassInverse X).symm) (eqToIso (edgeClassInverse_comp_lift X))

end Truncated

end SSet

namespace MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation

open SSet

private theorem nerveAdjunction_unit_comp (X : SSet.{u}) :
    (nerveAdjunction.unit.app X : X ⟶ nerve (hoFunctor.obj X)) ≫
        (coskAdj 2).unit.app (nerve (hoFunctor.obj X)) =
      (coskAdj 2).unit.app X ≫ (Truncated.cosk 2).map
        (Truncated.nerve₂Adj.unit.app ((truncation 2).obj X)) := by
  have h : nerveAdjunction.unit.app X =
      ((coskAdj 2).comp Truncated.nerve₂Adj).unit.app X ≫ Nerve.cosk₂Iso.inv.app _ := by
    rw [← nerveAdjunction.homEquiv_id, nerveAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_id]
    rfl
  have h₁ := congrArg (· ≫ Nerve.cosk₂Iso.hom.app (hoFunctor.obj X)) h
  refine h₁.trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (Nerve.cosk₂Iso.inv_hom_id_app (hoFunctor.obj X))).trans ?_
  exact (Category.comp_id _).trans (Adjunction.comp_unit_app _ _ _)

/-- The value of the unit of the nerve adjunction on an edge is the class of the edge. -/
theorem nerveAdjunction_unit_app_edge (X : SSet.{u}) (e : X _⦋1⦌) :
    (nerveAdjunction.unit.app X).app (op ⦋1⦌) e =
      ComposableArrows.mk₁ (Truncated.HomotopyCategory.homMk
        (Truncated.Edge.mk' (X := (truncation 2).obj X) e)) := by
  have h := (coskAdj 2).map_eq_of_comp_unit (X := X) (Y := nerve (hoFunctor.obj X))
    (nerveAdjunction.unit.app X) (Truncated.nerve₂Adj.unit.app ((truncation 2).obj X))
    (nerveAdjunction_unit_comp X)
  exact congrArg (fun f ↦ f.app (op ⟨⦋1⦌, by simp⟩) e) h

/-- The self-equivalence of the fundamental groupoid comparing the inverse of the equivalence with
the free groupoid used in the definition of the groupoid truncation with the classes of edges. -/
@[no_expose]
def edgeEquivalence (X : SSet.{u + 1}) : FundamentalGroupoid X ≌ FundamentalGroupoid X :=
  (Truncated.FundamentalGroupoid.equivalenceFreeGroupoid ((truncation 2).obj X)).trans
    (Truncated.edgeClassEquivalence ((truncation 2).obj X))

/-- After the self-equivalence of the fundamental groupoid, the value of the groupoid truncation on
an edge is the class of the edge. -/
theorem groupoidTruncation_edgeEquivalence_app (X : SSet.{u + 1}) (e : X _⦋1⦌) :
    (groupoidTruncation X ≫ nerveMap (edgeEquivalence X).functor).app (op ⦋1⦌) e =
      ComposableArrows.mk₁ (FundamentalGroupoid.homMk (Edge.mk' e)) := by
  refine (congrArg (fun z ↦ (nerveMap (edgeEquivalence X).functor).app (op ⦋1⦌)
    ((nerveMap (homotopyToFundamental X)).app (op ⦋1⦌) z))
      (nerveAdjunction_unit_app_edge X e)).trans ?_
  refine (congrArg ((nerveMap (edgeEquivalence X).functor).app (op ⦋1⦌))
    (nerveMap_app_mk₁ (homotopyToFundamental X) _)).trans ?_
  refine (nerveMap_app_mk₁ (edgeEquivalence X).functor _).trans ?_
  exact congrArg ComposableArrows.mk₁ (Truncated.lift_edgeClassFunctor_map_homMk
    ((truncation 2).obj X) (Truncated.Edge.mk' (X := (truncation 2).obj X) e))

/-! ### The fundamental groupoid of the nerve of a groupoid -/

section Nerve

variable (G : Type u) [Groupoid.{u} G]

/-- The comparison from the fundamental groupoid of the nerve of a groupoid to the groupoid. -/
def nerveFundamentalFunctor : SSet.FundamentalGroupoid (nerve G) ⥤ G :=
  FundamentalGroupoid.desc (X := nerve G) nerveEquiv (fun e ↦ nerve.homEquiv e) nerve.homEquiv_comp

private theorem nerveFundamentalFunctor_map_homMk {x y : (nerve G) _⦋0⦌} (e : Edge x y) :
    (nerveFundamentalFunctor G).map (FundamentalGroupoid.homMk e) = nerve.homEquiv e :=
  FundamentalGroupoid.desc_map_homMk (X := nerve G) nerveEquiv (fun e ↦ nerve.homEquiv e)
    nerve.homEquiv_comp e

/-- The functor from a groupoid to the fundamental groupoid of its nerve. -/
def nerveFundamentalInverse : G ⥤ SSet.FundamentalGroupoid (nerve G) where
  obj x := .mk (nerveEquiv.symm x)
  map f := FundamentalGroupoid.homMk (nerve.edgeMk f)
  map_id x := by rw [nerve.edgeMk_id, FundamentalGroupoid.homMk_id]
  map_comp f g := ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.homMk_comp.symm

/-- In a groupoid, the functor from the fundamental groupoid of its nerve is an equivalence. -/
instance isEquivalence_nerveFundamentalFunctor : (nerveFundamentalFunctor G).IsEquivalence := by
  refine (CategoryTheory.Equivalence.mk (nerveFundamentalFunctor G) (nerveFundamentalInverse G)
    (FundamentalGroupoid.natIsoMk (fun x ↦ eqToIso (congrArg SSet.FundamentalGroupoid.mk
      (nerveEquiv.symm_apply_apply x).symm)) fun {x y} e ↦ ?_)
    (NatIso.ofComponents (fun x ↦ Iso.refl _) fun f ↦ ?_)).isEquivalence_functor
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have h : (nerveFundamentalFunctor G ⋙ nerveFundamentalInverse G).map
        (FundamentalGroupoid.homMk (nerve.edgeMk f)) =
          FundamentalGroupoid.homMk (nerve.edgeMk f) :=
      congrArg (nerveFundamentalInverse G).map
        ((nerveFundamentalFunctor_map_homMk G _).trans (nerve.homEquiv_edgeMk f))
    exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (nerveFundamentalFunctor_map_homMk G _).trans (nerve.homEquiv_edgeMk f)

end Nerve

/-! ### The comparison criterion -/

section Comparison

variable {X : SSet.{u + 1}} {G : Type (u + 1)} [Groupoid.{u + 1} G] {G' : Type (u + 1)}
  [Groupoid.{u + 1} G'] (l : X ⟶ nerve G)

/-- The functor on the fundamental groupoid adjoint to a map to the nerve of a groupoid. -/
def adjointFunctor : SSet.FundamentalGroupoid X ⥤ G :=
  mapFundamentalGroupoid l ⋙ nerveFundamentalFunctor G

private theorem adjointFunctor_map_homMk {x y : X _⦋0⦌} (e : Edge x y) :
    (adjointFunctor l).map (FundamentalGroupoid.homMk e) = nerve.homEquiv (e.map l) :=
  (congrArg (nerveFundamentalFunctor G).map (mapFundamentalGroupoid_map_homMk l e)).trans
    (nerveFundamentalFunctor_map_homMk G (e.map l))

private theorem truncation_comp_adjointFunctor :
    (groupoidTruncation X ≫ nerveMap (edgeEquivalence X).functor) ≫ nerveMap (adjointFunctor l) =
      l := by
  refine nerve_hom_ext_of_edges fun e ↦ ?_
  refine (congrArg ((nerveMap (adjointFunctor l)).app (op ⦋1⦌))
    (groupoidTruncation_edgeEquivalence_app X e)).trans ?_
  refine (nerveMap_app_mk₁ (adjointFunctor l) _).trans ?_
  refine (congrArg ComposableArrows.mk₁ (adjointFunctor_map_homMk l (Edge.mk' e))).trans ?_
  exact (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-- **Comparison criterion for the groupoid truncation.** Let `l : X ⟶ nerve G` be a simplicial
homotopy equivalence and `Θ : G ⥤ G'` an equivalence of groupoids. If a functor `Φ` on the
fundamental groupoid of `X` agrees on vertices and edges with `l` followed by `Θ`, then the
groupoid truncation of `X` followed by the nerve of `Φ` is a realization equivalence. -/
theorem isRealizationEquiv_groupoidTruncation (hl : IsHomotopyEquiv l) (Θ : G ⥤ G')
    [Θ.IsEquivalence] (Φ : FundamentalGroupoid X ⥤ G')
    (hobj : ∀ x : X _⦋0⦌, Φ.obj (.mk x) = Θ.obj (nerveEquiv (l.app _ x)))
    (hmap : ∀ {x y : X _⦋0⦌} (e : Edge x y), Φ.map (FundamentalGroupoid.homMk e) =
      eqToHom (hobj x) ≫ Θ.map (nerve.homEquiv (e.map l)) ≫ eqToHom (hobj y).symm) :
    IsRealizationEquiv (groupoidTruncation X ≫ nerveMap Φ) := by
  have h₁ : (adjointFunctor l).IsEquivalence := by
    have := hl.isEquivalence_mapFundamentalGroupoid
    exact CategoryTheory.Functor.isEquivalence_trans _ _
  have h₂ : Φ = adjointFunctor l ⋙ Θ := by
    refine FundamentalGroupoid.functor_ext hobj fun e ↦ (hmap e).trans ?_
    rw [CategoryTheory.Functor.comp_map, adjointFunctor_map_homMk]
  have h₃ : Φ.IsEquivalence := by
    rw [h₂]
    exact CategoryTheory.Functor.isEquivalence_trans _ _
  have h₄ : IsRealizationEquiv (groupoidTruncation X ≫ nerveMap (edgeEquivalence X).functor) := by
    refine IsRealizationEquiv.of_comp (g := nerveMap (adjointFunctor l)) ?_
      (isHomotopyEquiv_nerveMap _).isRealizationEquiv
    rw [truncation_comp_adjointFunctor]
    exact hl.isRealizationEquiv
  exact (h₄.of_comp (isHomotopyEquiv_nerveMap _).isRealizationEquiv).comp
    (isHomotopyEquiv_nerveMap Φ).isRealizationEquiv

end Comparison

end MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation

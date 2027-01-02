/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.BoundaryFormula
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TailShift

/-!
# Products with a fixed class and boundary maps

The product of classes of arbitrary degree with a fixed class, followed by a map of coefficient
complexes, commutes with the boundary maps of two compatible sequences.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open HomologicalComplex CochainComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {N : NisTensorSystem k} [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)

/- A class of degree `p` as a map to the shifted complex. -/
def unshift {X P : CochainComplex (NisModules (k := k)) ℤ} {p : ℤ} (u : Q.obj X ⟶ (Q.obj P)⟦p⟧) :
    Q.obj X ⟶ Q.obj (P⟦p⟧) :=
  u ≫ (Q.commShiftIso p).inv.app P

private lemma sh_hom {X P : CochainComplex (NisModules (k := k)) ℤ} (a : Q.obj X ⟶ Q.obj P) :
    sh a ≫ (Q.commShiftIso (1 : ℤ)).hom.app P = (Q.commShiftIso (1 : ℤ)).hom.app X ≫
        a⟦(1 : ℤ)⟧' := by
  simp [sh]

private lemma unshift_connect {X Z P : CochainComplex (NisModules (k := k)) ℤ}
    (c : Q.obj Z ⟶ Q.obj (X⟦(1 : ℤ)⟧)) {m n : ℤ} (h : m + 1 = n)
    (x : Q.obj X ⟶ (Q.obj P)⟦m⟧) :
    unshift ((c ≫ (Q.commShiftIso (1 : ℤ)).hom.app X) ≫ x⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' _ m 1 n h).inv.app (Q.obj P)) =
      c ≫ sh (unshift x) ≫ Q.map
          ((CategoryTheory.shiftFunctorAdd' (CochainComplex (NisModules (k := k)) ℤ) m 1 n
          h).inv.app P) := by
  unfold unshift sh
  rw [Functor.commShiftIso_add' Q h, Functor.CommShift.isoAdd'_inv_app]
  simp

private lemma commShift_add (P : CochainComplex (NisModules (k := k)) ℤ) {m n : ℤ} (h : m + 1 = n) :
    Q.map ((CategoryTheory.shiftFunctorAdd' (CochainComplex (NisModules (k := k)) ℤ) m 1 n
        h).inv.app P) ≫ (Q.commShiftIso n).hom.app P =
      (Q.commShiftIso (1 : ℤ)).hom.app (P⟦m⟧) ≫ ((Q.commShiftIso m).hom.app P)⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' _ m 1 n h).inv.app (Q.obj P) := by
  rw [Functor.commShiftIso_add' Q h, Functor.CommShift.isoAdd'_hom_app, ← Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  simp

/- The tensor product of two shifted complexes maps to the shifted target. -/
def tail {P L R : CochainComplex (NisModules (k := k)) ℤ} (μ : cochainTensor N P L ⟶ R) (p r : ℤ) :
    cochainTensor N (P⟦p⟧) (L⟦r⟧) ⟶ R⟦p + r⟧ :=
  totTail N.functor μ p r

lemma tail_eq {P L R : CochainComplex (NisModules (k := k)) ℤ} (μ : cochainTensor N P L ⟶ R)
    (p r : ℤ) : tail μ p r = (tensorShiftIso N P L p r).hom ≫ μ⟦p + r⟧' := by
  simp only [tail, totTail, tensorShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc]

/- Shifting the first factor once more shifts this map. -/
private theorem tail_shift {P L R : CochainComplex (NisModules (k := k)) ℤ}
    (μ : cochainTensor N P L ⟶ R)
    {m n : ℤ} (r : ℤ) (h : m + 1 = n) (h' : m + r + 1 = n + r) :
    mapBifunctorMap ((CategoryTheory.shiftFunctorAdd' (CochainComplex (NisModules (k := k)) ℤ)
        m 1 n h).inv.app P) (𝟙 (L⟦r⟧)) N.functor (ComplexShape.up ℤ) ≫ tail μ n r =
      (mapBifunctorShift₁Iso (P⟦m⟧) (L⟦r⟧) N.functor 1).hom ≫ (tail μ m r)⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' (CochainComplex (NisModules (k := k)) ℤ)
          (m + r) 1 (n + r) h').inv.app R :=
  totTail_shift N.functor μ r h h'

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- The condition for a map out of a mapping cone with zero homotopy. -/
lemma desc_condition {K L M : CochainComplex (NisModules (k := k)) ℤ} {f : K ⟶ L} {g : L ⟶ M}
    (hg : f ≫ g = 0) : CochainComplex.HomComplex.δ (-1) 0
        (0 : CochainComplex.HomComplex.Cochain K M (-1)) =
      CochainComplex.HomComplex.Cochain.ofHom (f ≫ g) := by
  simp [hg]

section Cup
variable {A B Z Y A' B' Z' : CochainComplex (NisModules (k := k)) ℤ} (f : A ⟶ B) (g : B ⟶ Z) (hg : f
    ≫ g = 0)
  (hq : IsIso (Q.map (mappingCone.desc f 0 g (desc_condition hg))))
  (f' : A' ⟶ B') (g' : B' ⟶ Z') (hg' : f' ≫ g' = 0)
  (hq' : IsIso (Q.map (mappingCone.desc f' 0 g' (desc_condition hg'))))
  (φ : A' ⟶ cochainTensor N A Y) (ψ : B' ⟶ cochainTensor N B Y) (χ : Z' ⟶ cochainTensor N Z Y)
  (w : f' ≫ ψ = φ ≫ mapBifunctorMap f (𝟙 Y) N.functor (ComplexShape.up ℤ))
  (w' : g' ≫ χ = ψ ≫ mapBifunctorMap g (𝟙 Y) N.functor (ComplexShape.up ℤ))
  (hA : IsIso (tensorComparison N F₀ D A Y)) (hB : IsIso (tensorComparison N F₀ D B Y))
  (hZ : IsIso (tensorComparison N F₀ D Z Y))

private lemma tensorHom_post {X Y P L P' : CochainComplex (NisModules (k := k)) ℤ}
    (h : IsIso (tensorComparison N F₀ D X Y))
    (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) (a : P ⟶ P') :
    tensorHom F₀ D h (w ≫ Q.map a) v = tensorHom F₀ D h w v ≫
      Q.map (mapBifunctorMap a (𝟙 L) N.functor (ComplexShape.up ℤ)) := by
  apply tensorHom_unique
  rw [← Category.assoc, comparison_tensorHom, Category.assoc, ← comparison_natural,
    ← Category.assoc, dtensor_comp, CategoryTheory.Functor.map_id, Category.comp_id]

variable {P L R : CochainComplex (NisModules (k := k)) ℤ} (μ : cochainTensor N P L ⟶ R) (r : ℤ)
    (v : Q.obj Y ⟶ (Q.obj L)⟦r⟧)

/- The product with a fixed class, pulled back along a chain map. -/
def cupWith {X X' : CochainComplex (NisModules (k := k)) ℤ}
    (hX : IsIso (tensorComparison N F₀ D X Y)) (φ : X' ⟶ cochainTensor N X Y)
    (p : ℤ) (u : Q.obj X ⟶ (Q.obj P)⟦p⟧) : Q.obj X' ⟶ (Q.obj R)⟦p + r⟧ :=
  Q.map φ ≫ tensorHom F₀ D hX (unshift u) (unshift v) ≫ Q.map (tail μ p r) ≫
    (Q.commShiftIso (p + r)).hom.app R

include w w' hB in
/- **Products commute with boundary maps.** -/
theorem cup_connect {m n : ℤ} (h : m + 1 = n) (h' : m + r + 1 = n + r)
    (x : Q.obj A ⟶ (Q.obj P)⟦m⟧) :
    cupWith F₀ D μ r v hZ χ n ((connect f g hg hq ≫ (Q.commShiftIso (1 : ℤ)).hom.app A) ≫
        x⟦(1 : ℤ)⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ m 1 n h).inv.app (Q.obj P)) =
      (connect f' g' hg' hq' ≫ (Q.commShiftIso (1 : ℤ)).hom.app A') ≫
        (cupWith F₀ D μ r v hA φ m x)⟦(1 : ℤ)⟧' ≫
          (CategoryTheory.shiftFunctorAdd' _ (m + r) 1 (n + r) h').inv.app (Q.obj R) := by
  have b := tensorHom_boundary F₀ D f g hg hq f' g' hg' hq' φ ψ χ w w' hA hB hZ (unshift x)
    (unshift v)
  have t := congrArg Q.map (tail_shift μ r h h')
  rw [Q.map_comp, Q.map_comp, Q.map_comp] at t
  unfold cupWith
  rw [unshift_connect, ← Category.assoc (connect f g hg hq), tensorHom_post]
  calc
    _ = (Q.map χ ≫ tensorHom F₀ D hZ (connect f g hg hq ≫ sh (unshift x)) (unshift v)) ≫
        (Q.map (mapBifunctorMap ((CategoryTheory.shiftFunctorAdd'
            (CochainComplex (NisModules (k := k)) ℤ) m 1 n h).inv.app P) (𝟙 (L⟦r⟧)) N.functor
          (ComplexShape.up ℤ)) ≫ Q.map (tail μ n r)) ≫ (Q.commShiftIso (n + r)).hom.app R := by
      simp only [Category.assoc]
    _ = (Q.map χ ≫ tensorHom F₀ D hZ (connect f g hg hq ≫ sh (unshift x)) (unshift v) ≫
        Q.map (mapBifunctorShift₁Iso (P⟦m⟧) (L⟦r⟧) N.functor 1).hom) ≫
        Q.map ((tail μ m r)⟦(1 : ℤ)⟧')
            ≫ Q.map ((CategoryTheory.shiftFunctorAdd' (CochainComplex (NisModules (k := k)) ℤ)
                (m + r) 1 (n + r) h').inv.app R) ≫
          (Q.commShiftIso (n + r)).hom.app R := by
      rw [t]
      simp only [Category.assoc]
    _ = _ := by
      rw [b, commShift_add, ← sh_Q (tail μ m r)]
      simp only [Category.assoc, Functor.map_comp]
      rw [← Category.assoc (sh _) (sh _), ← sh_comp, ← Category.assoc (sh _), sh_hom]
      simp only [Category.assoc, Functor.map_comp]

end Cup

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone

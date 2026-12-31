/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.TensorFacts

/-!
# The boundary formula for maps of tensor products

Maps in the derived category out of two complexes at which the comparison with the derived tensor
product is invertible induce maps of ordinary tensor products. This is functorial, compatible with
the shift of the first factor, and with boundary maps.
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

/- The map of ordinary tensor products induced by two maps in the derived category. -/
def tensorHom {X Y P L : CochainComplex (NisModules (k := k)) ℤ}
    (h : IsIso (tensorComparison N F₀ D X Y)) (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) : Q.obj (cochainTensor N X Y) ⟶ Q.obj (cochainTensor N P L) :=
  (asIso (tensorComparison N F₀ D X Y)).inv ≫ derivedTensorMap N F₀ D w v ≫
    tensorComparison N F₀ D P L

section Calculus
variable {X Y P L R M : CochainComplex (NisModules (k := k)) ℤ}
    (h : IsIso (tensorComparison N F₀ D X Y))

lemma comparison_tensorHom (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    tensorComparison N F₀ D X Y ≫ tensorHom F₀ D h w v =
      derivedTensorMap N F₀ D w v ≫ tensorComparison N F₀ D P L := by
  unfold tensorHom
  exact (asIso (tensorComparison N F₀ D X Y)).hom_inv_id_assoc _

lemma tensorHom_unique (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L)
    (a : Q.obj (cochainTensor N X Y) ⟶ Q.obj (cochainTensor N P L))
    (ha : tensorComparison N F₀ D X Y ≫ a =
      derivedTensorMap N F₀ D w v ≫ tensorComparison N F₀ D P L) : tensorHom F₀ D h w v = a := by
  apply (cancel_epi (tensorComparison N F₀ D X Y)).mp
  rw [ha, comparison_tensorHom]

private lemma tensorHom_Q (g : X ⟶ P) (l : Y ⟶ L) : tensorHom F₀ D h (Q.map g) (Q.map l) =
    Q.map (mapBifunctorMap g l N.functor (ComplexShape.up ℤ)) :=
  tensorHom_unique F₀ D h _ _ _ (comparison_natural N F₀ D g l).symm

private lemma tensorHom_comp (h' : IsIso (tensorComparison N F₀ D P L)) (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) (w' : Q.obj P ⟶ Q.obj R) (v' : Q.obj L ⟶ Q.obj M) :
    tensorHom F₀ D h w v ≫ tensorHom F₀ D h' w' v' = tensorHom F₀ D h (w ≫ w') (v ≫ v') := by
  refine (tensorHom_unique F₀ D h _ _ _ ?_).symm
  rw [← Category.assoc, comparison_tensorHom, Category.assoc, comparison_tensorHom,
    ← Category.assoc, dtensor_comp]

private lemma tensorHom_id : tensorHom F₀ D h (𝟙 (Q.obj X)) (𝟙 (Q.obj Y)) = 𝟙 _ := by
  apply tensorHom_unique
  simp [derivedTensorMap]

private lemma tensorHom_isIso (h' : IsIso (tensorComparison N F₀ D P L)) (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) [IsIso w] [IsIso v] : IsIso (tensorHom F₀ D h w v) :=
  ⟨tensorHom F₀ D h' (inv w) (inv v),
    by rw [tensorHom_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, tensorHom_id],
    by rw [tensorHom_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, tensorHom_id]⟩

/- Induced maps are compatible with the shift of the first factor. -/
private theorem tensorHom_shift (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    tensorHom F₀ D (comparison_shift F₀ D h) (sh w) v ≫
        Q.map (mapBifunctorShift₁Iso P L N.functor 1).hom =
      Q.map (mapBifunctorShift₁Iso X Y N.functor 1).hom ≫ sh (tensorHom F₀ D h w v) := by
  obtain ⟨X', i, hi, g, hX', ew⟩ := flat_roof F₀ w
  obtain ⟨Y', l, hl, m, _, ev⟩ := flat_roof F₀ v
  have h' := comparison_flat F₀ D hX' Y'
  have h₁ := comparison_shift F₀ D h
  have h₁' := comparison_shift F₀ D h'
  have hi' : IsIso (Q.map (i⟦(1 : ℤ)⟧')) := by
    rw [← sh_Q]
    unfold sh
    infer_instance
  have e₁ : Q.map (mapBifunctorMap (i⟦(1 : ℤ)⟧') l N.functor (ComplexShape.up ℤ)) ≫
      tensorHom F₀ D h₁ (sh w) v =
        Q.map (mapBifunctorMap (g⟦(1 : ℤ)⟧') m N.functor (ComplexShape.up ℤ)) := by
    rw [← tensorHom_Q F₀ D h₁', tensorHom_comp, ← sh_Q, ← sh_comp, ew, ev, sh_Q, tensorHom_Q]
  have e₂ : Q.map (mapBifunctorMap i l N.functor (ComplexShape.up ℤ)) ≫ tensorHom F₀ D h w v =
      Q.map (mapBifunctorMap g m N.functor (ComplexShape.up ℤ)) := by
    rw [← tensorHom_Q F₀ D h', tensorHom_comp, ew, ev, tensorHom_Q]
  have hE : IsIso (Q.map (mapBifunctorMap (i⟦(1 : ℤ)⟧') l N.functor (ComplexShape.up ℤ))) := by
    rw [← tensorHom_Q F₀ D h₁']
    exact tensorHom_isIso F₀ D h₁' h₁ _ _
  have n₁ := congrArg Q.map (shift_natural (N := N) g m)
  have n₂ := congrArg Q.map (shift_natural (N := N) i l)
  rw [Q.map_comp, Q.map_comp] at n₁ n₂
  apply (cancel_epi (Q.map (mapBifunctorMap (i⟦(1 : ℤ)⟧') l N.functor (ComplexShape.up ℤ)))).mp
  rw [← Category.assoc, e₁, n₁, ← Category.assoc, n₂, Category.assoc, ← sh_Q (mapBifunctorMap i l
    N.functor (ComplexShape.up ℤ)), ← sh_comp, e₂, sh_Q]

end Calculus

/- The boundary map of a sequence whose mapping cone is a resolution of the last term. -/
def connect {A B Z : CochainComplex (NisModules (k := k)) ℤ} (f : A ⟶ B) (g : B ⟶ Z) (hg : f ≫ g
    = 0)
    (hq : IsIso (Q.map (mappingCone.desc f 0 g (by simp [hg])))) :
    Q.obj Z ⟶ Q.obj (A⟦(1 : ℤ)⟧) :=
  inv (Q.map (mappingCone.desc f 0 g (by simp [hg]))) ≫ Q.map (mappingCone.triangle f).mor₃

section Boundary
variable {A B Z Y A' B' Z' : CochainComplex (NisModules (k := k)) ℤ} (f : A ⟶ B) (g : B ⟶ Z) (hg : f
    ≫ g = 0)
  (hq : IsIso (Q.map (mappingCone.desc f 0 g (by simp [hg]))))
  (f' : A' ⟶ B') (g' : B' ⟶ Z') (hg' : f' ≫ g' = 0)
  (hq' : IsIso (Q.map (mappingCone.desc f' 0 g' (by simp [hg']))))
  (φ : A' ⟶ cochainTensor N A Y) (ψ : B' ⟶ cochainTensor N B Y) (χ : Z' ⟶ cochainTensor N Z Y)
  (w : f' ≫ ψ = φ ≫ mapBifunctorMap f (𝟙 Y) N.functor (ComplexShape.up ℤ))
  (w' : g' ≫ χ = ψ ≫ mapBifunctorMap g (𝟙 Y) N.functor (ComplexShape.up ℤ))
  (hA : IsIso (tensorComparison N F₀ D A Y)) (hB : IsIso (tensorComparison N F₀ D B Y))
  (hZ : IsIso (tensorComparison N F₀ D Z Y))

include w w' hA hB in
/- Induced maps are compatible with boundary maps. -/
private theorem tensorHom_connect :
    Q.map χ ≫ tensorHom F₀ D hZ (connect f g hg hq) (𝟙 (Q.obj Y)) ≫
        Q.map (mapBifunctorShift₁Iso A Y N.functor 1).hom =
      connect f' g' hg' hq' ≫ Q.map (φ⟦(1 : ℤ)⟧') := by
  obtain ⟨κ, h₁, h₂⟩ := cone_exists φ ψ w
  have h₂ := congrArg Q.map (h₂ g g' hg hg' χ w')
  have h₁ := congrArg Q.map h₁
  simp only [Q.map_comp] at h₂ h₁
  have hc := comparison_cone F₀ D f hA hB
  have e₂ : Q.map (mapBifunctorMap (mappingCone.desc f 0 g (by simp [hg])) (𝟙 Y) N.functor
      (ComplexShape.up ℤ)) ≫ tensorHom F₀ D hZ (connect f g hg hq) (𝟙 (Q.obj Y)) =
        Q.map (mapBifunctorMap (mappingCone.triangle f).mor₃ (𝟙 Y) N.functor
          (ComplexShape.up ℤ)) := by
    rw [← tensorHom_Q F₀ D hc, tensorHom_comp, Category.comp_id, connect,
      IsIso.hom_inv_id_assoc, tensorHom_Q]
  apply (cancel_epi (Q.map (mappingCone.desc f' 0 g' (by simp [hg'])))).mp
  rw [← Category.assoc, ← h₂, Category.assoc, ← Category.assoc _ (tensorHom F₀ D hZ _ _), e₂,
    connect, ← Category.assoc _ _ (Q.map (φ⟦(1 : ℤ)⟧')), IsIso.hom_inv_id_assoc]
  exact h₁

include w w' hB in
/- The boundary formula with coefficients. -/
theorem tensorHom_boundary {P L : CochainComplex (NisModules (k := k)) ℤ} (x : Q.obj A ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) :
    Q.map χ ≫ tensorHom F₀ D hZ (connect f g hg hq ≫ sh x) v ≫
        Q.map (mapBifunctorShift₁Iso P L N.functor 1).hom =
      connect f' g' hg' hq' ≫ sh (Q.map φ ≫ tensorHom F₀ D hA x v) := by
  have e : tensorHom F₀ D hZ (connect f g hg hq ≫ sh x) v =
      tensorHom F₀ D hZ (connect f g hg hq) (𝟙 (Q.obj Y)) ≫
        tensorHom F₀ D (comparison_shift F₀ D hA) (sh x) v := by
    rw [tensorHom_comp, Category.id_comp]
  have b := tensorHom_connect F₀ D f g hg hq f' g' hg' hq' φ ψ χ w w' hA hB hZ
  rw [e, sh_comp, sh_Q, Category.assoc, tensorHom_shift F₀ D hA, ← Category.assoc, ← Category.assoc,
    Category.assoc (Q.map χ), b, Category.assoc]

end Boundary

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone

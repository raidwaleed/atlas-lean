/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Extending a smooth morphism locally along a closed immersion

Let `Y → X` be smooth and `X → A` a closed immersion. Locally near any point of `Y`, the
smooth morphism is the base change of a smooth morphism to an open of `A`. Neither a ground
field nor a finiteness assumption on the schemes is needed.

On affine charts we lift a standard smooth presentation along the surjection of coefficient
rings. Its relations lift, but the Jacobian determinant need not be a unit on the lifted
model. Invert that determinant. It was already a unit on the original chart, so the base
change is unchanged. This proves the result without choosing a projection over a field.

## References

* Related work: [J. Kollár, *Resolution of singularities – Seattle lecture*
  (Lemma 41, p. 27, v3)][kollar2005seattle] (not read; unverified).
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Smooth

universe u

section Rings

open Algebra TensorProduct

-- Inverting the chosen minor makes a presubmersive presentation submersive.
private lemma smooth_away_jacobian {A B ι σ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Finite ι] [Finite σ] (Q : PreSubmersivePresentation A B ι σ) :
    IsStandardSmooth A (Localization.Away Q.jacobian) := by
  let D := Localization.Away Q.jacobian
  let L := PreSubmersivePresentation.localizationAway D Q.jacobian
  have hu : IsUnit (L.comp Q).jacobian := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def, PreSubmersivePresentation.localizationAway_jacobian]
    have h : IsUnit (algebraMap B D Q.jacobian) := IsLocalization.Away.algebraMap_isUnit _
    exact h.mul h
  exact (show SubmersivePresentation A D _ _ from ⟨L.comp Q, hu⟩).isStandardSmooth

-- Localization at an element that becomes a unit does not change the base change.
private lemma tensor_localization {A R B S : Type u} [CommRing A] [CommRing R] [CommRing B]
    [CommRing S] [Algebra A R] [Algebra A B] [Algebra R S] (e : R ⊗[A] B ≃ₐ[R] S)
    (g : B) (h : IsUnit (e (1 ⊗ₜ[A] g))) :
    Nonempty (R ⊗[A] Localization.Away g ≃ₐ[R] S) := by
  have hu : IsUnit ((1 : R) ⊗ₜ[A] g) := by simpa using h.map e.symm
  let e₁ := IsLocalization.Away.tensorProductEquivTMulRight A R g (Localization.Away g)
  let e₂ := IsLocalization.atUnit (R ⊗[A] B) (Localization.Away ((1 : R) ⊗ₜ[A] g)) _ hu
  exact ⟨e₁.trans ((e₂.symm.restrictScalars R).trans e)⟩

private lemma lift_standardSmooth (A R S : Type u) [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra R S] [Algebra A S] [IsScalarTower A R S]
    (hf : Function.Surjective (algebraMap A R)) [IsStandardSmooth R S] :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D),
      IsStandardSmooth A D ∧ Nonempty (R ⊗[A] D ≃ₐ[R] S) := by
  classical
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := IsStandardSmooth.out (R := R) (S := S)
  let : P.HasCoeffs A := ⟨fun x _ ↦ hf x⟩
  let Q := P.toPreSubmersivePresentation.ofHasCoeffs A
  let e := P.toPresentation.tensorModelOfHasCoeffsEquiv A
  refine ⟨Localization.Away Q.jacobian, inferInstance, inferInstance, smooth_away_jacobian Q,
    tensor_localization e Q.jacobian ?_⟩
  let : Fintype σ := Fintype.ofFinite _
  have he : Q.jacobian = Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs A) := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact PreSubmersivePresentation.ofHasCoeffs_algebra_algebraMap_apply
      P.toPreSubmersivePresentation A (P.jacobianOfHasCoeffs A)
  rw [he, Presentation.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul,
    SubmersivePresentation.aeval_jacobianOfHasCoeffs]
  exact P.jacobian_isUnit

private lemma pushout_standardSmooth {A R S : CommRingCat.{u}} (f : A ⟶ R) (g : R ⟶ S)
    (hf : Function.Surjective f) (hg : g.hom.IsStandardSmooth) :
    ∃ (D : CommRingCat.{u}) (a : A ⟶ D) (b : D ⟶ S),
      a.hom.Smooth ∧ CategoryTheory.IsPushout f a g b := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (g.hom.comp f.hom).toAlgebra
  have : IsScalarTower A R S := .of_algebraMap_eq fun _ ↦ rfl
  have : IsStandardSmooth R S := hg
  obtain ⟨D, _, _, hD, ⟨e⟩⟩ := lift_standardSmooth A R S hf
  refine ⟨.of D, CommRingCat.ofHom (algebraMap A D),
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ e.toCommRingCatIso.hom,
    (RingHom.isStandardSmooth_algebraMap.mpr hD).smooth, ?_⟩
  refine (CommRingCat.isPushout_tensorProduct A R D).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) e.toCommRingCatIso (by simp; rfl) (by simp) ?_ (by simp)
  ext r
  exact e.commutes r

end Rings

open TopologicalSpace

-- Choose a standard smooth chart while keeping the prescribed affine open on the target.
private lemma standard_chart {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) (y : Y) (hy : h y ∈ W) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V) (_ : y ∈ V) (e : V ≤ h ⁻¹ᵁ W),
      (h.appLE W V e).hom.IsStandardSmooth := by
  obtain ⟨B, hB, hyB, hBW⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ h ⁻¹ᵁ W from hy)
  have hs := RingHom.smooth_iff_locally_isStandardSmooth.mp (h.smooth_appLE hW hB hBW)
  obtain ⟨s, htop, hloc⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmooth_respectsIso _).mp hs
  have hcover := iSup_basicOpen_of_span_eq_top B _ htop
  obtain ⟨r, hr, hyr⟩ : ∃ r ∈ s, y ∈ Y.basicOpen r := by
    have hm : y ∈ ⨆ r ∈ (s : Set Γ(Y, B)), Y.basicOpen r := by rwa [hcover]
    simpa using hm
  have : IsLocalization.Away r Γ(Y, Y.basicOpen r) := hB.isLocalization_basicOpen r
  refine ⟨_, hB.basicOpen r, hyr, (Y.basicOpen_le r).trans hBW, ?_⟩
  rw [← h.appLE_map hBW (homOfLE (Y.basicOpen_le r)).op]
  exact hloc r hr Γ(Y, Y.basicOpen r)

/-- **Local extension of a smooth morphism across a closed immersion.** Let `Y → X` be a
smooth morphism of schemes and let `X → A` be a closed immersion. Fix a point `y` in `Y` and
any affine open neighbourhood `U` of its image in `A`. There is an affine open neighbourhood
`V` of `y` mapping into the preimage `W` of `U` in `X` and a smooth morphism `D → U` with `D`
affine, together with a closed immersion `V → D` that identifies `V` with the fibre product
of `W` and `D` over `U` via the restriction of `Y → X`. -/
theorem exists_affine_local_closedImmersion_isPullback {X Y A : Scheme.{u}}
    (h : Y ⟶ X) [Smooth h] (i : X ⟶ A) [IsClosedImmersion i] (y : Y)
    {U : A.Opens} (hU : IsAffineOpen U) (hy : i (h y) ∈ U) :
    ∃ (V : Y.Opens) (e : V ≤ h ⁻¹ᵁ (i ⁻¹ᵁ U)) (D : Scheme.{u})
      (j : V.toScheme ⟶ D) (g : D ⟶ U.toScheme), y ∈ V ∧ IsAffineOpen V ∧ IsAffine D ∧
      IsClosedImmersion j ∧ Smooth g ∧ IsPullback (h.resLE (i ⁻¹ᵁ U) V e) j (i ∣_ U) g := by
  have hW := hU.preimage i
  obtain ⟨V, hV, hyV, e, hs⟩ := standard_chart h hW y hy
  obtain ⟨B, a, b, ha, hp⟩ := pushout_standardSmooth (i.app U) _ (i.app_surjective U hU) hs
  let j := hV.isoSpec.hom ≫ Spec.map b
  let g := Spec.map a ≫ hU.isoSpec.inv
  have hpb : IsPullback (h.resLE (i ⁻¹ᵁ U) V e) j (i ∣_ U) g := by
    refine (isPullback_SpecMap_of_isPushout _ _ _ _ hp).of_iso hV.isoSpec.symm
      hW.isoSpec.symm (Iso.refl _) hU.isoSpec.symm ?_ (by simp [j]) ?_ (by simp [g])
    · apply (cancel_mono (i ⁻¹ᵁ U).ι).mp
      rw [Category.assoc, Category.assoc, Iso.symm_hom, Iso.symm_hom, IsAffineOpen.isoSpec_inv_ι,
        IsAffineOpen.SpecMap_appLE_fromSpec, Scheme.Hom.resLE_comp_ι,
        IsAffineOpen.isoSpec_inv_ι_assoc]
    · apply (cancel_mono U.ι).mp
      rw [Category.assoc, Category.assoc, Iso.symm_hom, Iso.symm_hom, IsAffineOpen.isoSpec_inv_ι,
        Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec, morphismRestrict_ι,
        IsAffineOpen.isoSpec_inv_ι_assoc]
  have : Smooth (Spec.map a) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ha
  exact ⟨V, e, Spec B, j, g, hyV, hV, inferInstance,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb inferInstance,
    inferInstanceAs (Smooth (Spec.map a ≫ hU.isoSpec.inv)), hpb⟩

-- Keep the infinite-field and finite-type hypotheses of the original statement.
/-- **Local embeddings of smooth morphisms.** Kollár states that if $k$ is an infinite field,
$X$, $Y$ and $A_X$ are finite-type $k$-schemes, $h : Y \to X$ is smooth, and
$i : X \hookrightarrow A_X$ is a closed immersion, then for each point $y$ of $Y$ there are
open neighbourhoods $V$ of $y$ and $U$ of $i(h(y))$ such that $h(V) \subseteq i^{-1}(U)$.
There are a scheme $A_Y^0$, a closed immersion $j : V \hookrightarrow A_Y^0$, and a smooth
morphism $h_A : A_Y^0 \to U$ such that $j$ and the restriction of $h$ exhibit $V$ as the
fibre product of $A_Y^0$ and $i^{-1}(U)$ over $U$, using the restriction of $i$.

Source: [J. Kollár, *Resolution of singularities – Seattle lecture*
(Lemma 41, p. 27, v3)][kollar2005seattle] (not read; unverified). -/
@[nolint unusedArguments]
theorem exists_local_closedImmersion_isPullback (k : Type u) [Field k] [Infinite k]
    {X Y Aₓ : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType Aₓ.hom] [QuasiCompact Aₓ.hom]
    (h : Y ⟶ X) [Smooth h.left] (i : X ⟶ Aₓ) [IsClosedImmersion i.left] (y : Y.left) :
    ∃ (U : Aₓ.left.Opens) (V : Y.left.Opens)
      (e : V ≤ h.left ⁻¹ᵁ (i.left ⁻¹ᵁ U)) (Aᵧ : Scheme.{u})
      (j : V.toScheme ⟶ Aᵧ) (hA : Aᵧ ⟶ U.toScheme),
      y ∈ V ∧ i.left (h.left y) ∈ U ∧ IsClosedImmersion j ∧ Smooth hA ∧
        IsPullback (h.left.resLE (i.left ⁻¹ᵁ U) V e) j (i.left ∣_ U) hA := by
  obtain ⟨U, hU, hy, -⟩ := Opens.isBasis_iff_nbhd.mp Aₓ.left.isBasis_affineOpens
    (Opens.mem_top (i.left (h.left y)))
  obtain ⟨V, e, D, j, g, hyV, -, -, hj, hg, hp⟩ :=
    exists_affine_local_closedImmersion_isPullback h.left i.left y hU hy
  exact ⟨U, V, e, D, j, g, hyV, hy, hj, hg, hp⟩

end AlgebraicGeometry.Smooth

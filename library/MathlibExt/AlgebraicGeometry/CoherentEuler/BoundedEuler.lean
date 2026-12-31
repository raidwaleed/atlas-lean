/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.ResolutionCohomology
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
public import MathlibExt.AlgebraicGeometry.CoherentEuler.DerivedDirectImage
public import MathlibExt.AlgebraicGeometry.ModelIntersectionDegrees

/-!
# Euler numbers of presentations of the derived direct image

* `boundedEuler_presentation`: let `f : X ⟶ Spec K` be a scheme over a field and `E` a sheaf of
  modules on `X`. The Euler number of a bounded complex of finite-dimensional vector spaces that
  presents the derived direct image of `E` is the Euler characteristic of `E`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries DerivedDirectImage

universe u

/-! ### Global sections over the spectrum of a field -/

section Point

variable {K : Type u} [Field K]

private instance instPreservesZeroMorphismsModuleSpecΓ :
    (moduleSpecΓFunctor (R := .of K)).PreservesZeroMorphisms :=
  have : (moduleSpecΓFunctor (R := .of K)).IsRightAdjoint := tilde.adjunction.isRightAdjoint
  Functor.preservesZeroMorphisms_of_isRightAdjoint _

private theorem app_top_surjective_of_epi {M N : (Spec (.of K)).Modules} (φ : M ⟶ N) [Epi φ] :
    Function.Surjective (φ.app ⊤) := by
  intro s
  let y : Spec (.of K) := default
  obtain ⟨V, i, hy, t, ht⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective φ).1 inferInstance
    ⊤ s y trivial
  have hV : V = ⊤ := by
    ext z
    rw [Subsingleton.elim z y]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hy⟩
  subst hV
  refine ⟨t, ht.trans ?_⟩
  exact rs_self N i s

private instance instPreservesEpimorphismsModuleSpecΓ :
    (moduleSpecΓFunctor (R := .of K)).PreservesEpimorphisms where
  preserves φ _ := (ModuleCat.epi_iff_surjective _).2 (app_top_surjective_of_epi φ)

private instance instPreservesHomologyModuleSpecΓ :
    (moduleSpecΓFunctor (R := .of K)).PreservesHomology := by
  have : PreservesLimits (moduleSpecΓFunctor (R := .of K)) :=
    tilde.adjunction.rightAdjoint_preservesLimits
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

-- The sections of direct images over the spectrum of a field, naturally in the sheaf.
private def pushSecIso : Scheme.Modules.pushforward f ⋙ moduleSpecΓFunctor (R := .of K) ≅
    sectionsFunctor f :=
  NatIso.ofComponents (fun M ↦ (LinearEquiv.refl K (Sec f M)).toModuleIso) fun _ ↦ rfl

end Point

/-! ### Homology of isomorphic objects of the derived category -/

section Derived

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

-- Complexes which are isomorphic in the derived category have isomorphic homology.
private def homologyIsoOfQIso {C D : CochainComplex A ℤ}
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D) (n : ℤ) :
    C.homology n ≅ D.homology n :=
  ((DerivedCategory.homologyFunctorFactors A n).app C).symm ≪≫
    (DerivedCategory.homologyFunctor A n).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app D

end Derived

/-! ### Euler characteristics of bounded complexes -/

section Euler

open BoundedProjectiveDeterminants ModelIntersectionDegrees

variable {K : Type} [Field K] (C : BoundedProjectiveDeterminants.Complex K)

-- The rank of the differential into degree `i`.
private def rk (i : ℤ) : ℤ := Module.finrank K (LinearMap.range (C.cochain.d (i - 1) i).hom)

private theorem finrank_X (i : ℤ) : (Module.finrank K (C.cochain.X i) : ℤ) =
    Module.finrank K (C.cochain.homology i) + rk C i + rk C (i + 1) := by
  let S := C.cochain.sc' (i - 1) i (i + 1)
  have : Module.Finite K S.X₂ := C.finite i
  have h₁ : Module.finrank K (C.cochain.homology i) = Module.finrank K S.homology :=
    (C.cochain.homologyIsoSc' _ _ _ (by simp) (by simp)).toLinearEquiv.finrank_eq
  rw [rk, rk, add_sub_cancel_right, h₁]
  exact_mod_cast (finrank_homology S).symm

private theorem finrank_eq_zero_of_isZero {M : ModuleCat.{0} K} (h : IsZero M) :
    Module.finrank K M = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  exact Module.finrank_zero_of_subsingleton

/-- Let `C` be a bounded cochain complex of finite-dimensional vector spaces over a field `K`. If an
integer-valued function `g` of the degree vanishes in every degree in which the term of `C` is zero,
then the function that sends `i` to `(-1) ^ i * g i` has finite support. -/
private theorem hasFiniteSupport_negOnePow_mul {g : ℤ → ℤ}
    (h : ∀ i, IsZero (C.cochain.X i) → g i = 0) :
    (fun i : ℤ ↦ (i.negOnePow : ℤ) * g i).HasFiniteSupport :=
  (support_finite K C).subset fun i hi h₀ ↦ hi (by simp only [h i h₀, mul_zero])

/-- Let `C` be a bounded cochain complex of finite-dimensional vector spaces over a field `K`. The
Euler number of `C` is the sum over all integers `i` of `(-1) ^ i` times the dimension of the term
of `C` in degree `i`. -/
private theorem boundedEuler_eq_finsum : boundedEuler C =
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank K (C.cochain.X i) : ℤ) := by
  have h : (fun i : ℤ ↦ (i.negOnePow : ℤ) * (Module.finrank K (C.cochain.X i) : ℤ)).support ⊆
      (support_finite K C).toFinset := fun i hi ↦ (support_finite K C).mem_toFinset.2 fun h₀ ↦
    hi (by simp only [finrank_eq_zero_of_isZero h₀, Nat.cast_zero, mul_zero])
  rw [finsum_eq_sum_of_support_subset _ h, boundedEuler, degrees,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [Int.negOnePow_even i hi, Units.val_one, one_mul]
  · rw [Int.negOnePow_odd i (Int.not_even_iff_odd.1 hi), Units.val_neg, Units.val_one, neg_one_mul]

/-- Let `C` be a bounded cochain complex of finite-dimensional vector spaces over a field `K`. The
Euler number of `C` is the sum over all integers `i` of `(-1) ^ i` times the dimension of the
homology of `C` in degree `i`. -/
private theorem boundedEuler_eq_homology : boundedEuler C =
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank K (C.cochain.homology i) : ℤ) := by
  let g (i : ℤ) : ℤ := (i.negOnePow : ℤ) * rk C i
  have hg : g.HasFiniteSupport := hasFiniteSupport_negOnePow_mul C fun i h ↦ by
    rw [rk, h.eq_of_tgt (C.cochain.d (i - 1) i) 0]
    simp
  have hX := hasFiniteSupport_negOnePow_mul C fun i h ↦
    Nat.cast_eq_zero.2 (finrank_eq_zero_of_isZero h)
  have hh := hasFiniteSupport_negOnePow_mul C fun i h ↦ Nat.cast_eq_zero.2
    (finrank_eq_zero_of_isZero (HomologicalComplex.ExactAt.of_isZero h).isZero_homology)
  have hg' : (fun i ↦ g (i + 1)).HasFiniteSupport :=
    Set.Finite.preimage (add_left_injective (1 : ℤ)).injOn hg
  have e : ∑ᶠ i, g (i + 1) = ∑ᶠ i, g i := finsum_comp_equiv (Equiv.addRight (1 : ℤ))
  rw [boundedEuler_eq_finsum, ← add_left_inj (∑ᶠ i, g i), ← finsum_add_distrib hh hg, ← e,
    ← finsum_add_distrib hX hg']
  refine finsum_congr fun i ↦ ?_
  simp only [g, finrank_X, Int.negOnePow_succ, Units.val_neg]
  ring

end Euler

/-! ### Presentations of the derived direct image -/

section Presentation

open RelativeDeterminantPairings AffineDerivedCoefficientModules BoundedProjectiveDeterminants
open ModelIntersectionDegrees FourierMukai

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (E : X.Modules)
  (P : AffinePresentation (directImage f E) (.of K) (𝟙 (Spec (.of K))))

-- The homology of a presentation of the derived direct image.
private def presentationHomologyIso (I : InjectiveResolution E) (n : ℤ) :
    P.complex.cochain.homology n ≅ (secComplex f I).homology n := by
  have : PreservesFiniteLimits (tilde.functor (.of K)) :=
    CoherentClosure.instPreservesFiniteLimitsTildeFunctor
  let G := moduleSpecΓFunctor (R := .of K)
  let J := ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    I.cochainComplex
  let T := tildeComplex (.of K) P.complex.cochain
  let e₁ : DerivedCategory.Q.obj T ≅ DerivedCategory.Q.obj J :=
    ((derivedTildeFactors (.of K)).app P.complex.cochain).symm ≪≫ P.comparison ≪≫
      (derivedPullbackIdIso _).app _ ≪≫ derivedPushforwardSingleIso f I
  let e₂ : P.complex.cochain ≅ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj T :=
    (Functor.mapHomologicalComplexIdIso _ _).symm.app P.complex.cochain ≪≫
      (NatIso.mapHomologicalComplex (tilde.toTildeΓNatIso (R := .of K))
        (ComplexShape.up ℤ)).app P.complex.cochain
  let e₃ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj J ≅ secComplex f I :=
    (NatIso.mapHomologicalComplex (pushSecIso f) (ComplexShape.up ℤ)).app I.cochainComplex
  exact (HomologicalComplex.homologyMapIso e₂ n) ≪≫ (T.sc n).mapHomologyIso G ≪≫
    G.mapIso (homologyIsoOfQIso e₁ n) ≪≫ ((J.sc n).mapHomologyIso G).symm ≪≫
      HomologicalComplex.homologyMapIso e₃ n

/-- **Euler number of a presentation of the derived direct image.** Assume that derived pullbacks
and derived direct images of complexes of sheaves of modules exist. Let `f : X ⟶ Spec K` be a
morphism of schemes with `K` a field and `E` a sheaf of modules on `X`. Let `C` be a bounded complex
of finite-dimensional vector spaces over `K` with an isomorphism, in the derived category of
`Spec K`, between the associated complex of sheaves and the pullback along the identity of the
derived direct image of `E` (`AffinePresentation`). Then the sum over the degrees `i` of `(-1) ^ i`
times the dimension of the term of `C` in degree `i` is the Euler characteristic of `E` (`chi`). -/
theorem boundedEuler_presentation : boundedEuler P.complex = chi f E := by
  let I := injectiveResolution E
  have h (i : ℤ) (hi : i ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      Module.finrank K (P.complex.cochain.homology i) = 0 :=
    (presentationHomologyIso f E P I i).toLinearEquiv.finrank_eq.trans (finrank_eq_zero_of_isZero
      (isZero_homology_secComplex f I (not_le.1 fun h₀ ↦ hi ⟨i.toNat, Int.toNat_of_nonneg h₀⟩)))
  rw [boundedEuler_eq_homology, chi, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ _ (Set.range (Nat.cast : ℕ → ℤ)) fun i hi ↦
      iff_of_true trivial (by_contra fun h₀ ↦ hi (by simp only [h i h₀, Nat.cast_zero, mul_zero])),
    finsum_mem_range Nat.cast_injective]
  refine finsum_congr fun n ↦ ?_
  rw [Int.coe_negOnePow_natCast, (presentationHomologyIso f E P I n).toLinearEquiv.finrank_eq,
    (nonempty_homology_secComplex f I n).some.finrank_eq]

end Presentation

end MathlibExt.AlgebraicGeometry.ModulesCohomology

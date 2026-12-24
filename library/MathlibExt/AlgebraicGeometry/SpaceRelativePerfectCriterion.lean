/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
import MathlibExt.AlgebraicGeometry.BoundedAffinePerfectApproximation
import MathlibExt.Algebra.Category.ModuleCat.TensorTruncation
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Relative perfection on affine charts of an algebraic space

A lower Tor bound lets us cut off a finite-projective resolution at a flat
cokernel. Conversely, resolving a bounded presentation gives the same Tor bounds
as its term bounds. Neither operation changes the chart or its coefficient map.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations

universe u

attribute [local instance] HasDerivedCategory.standard

section Truncation

variable {A B : CommRingCat.{u}} {α : A ⟶ B} {K : CochainComplex (ModuleCat.{u} B) ℤ}
  (R : PseudoCoherentResolution B K)

-- Truncate brutally one degree before the requested range, so the incoming
-- differential in the first degree of that range is unchanged.
private lemma pseudoCoherent_of_resolution {V : CochainComplex (ModuleCat.{u} B) ℤ}
    (π : R.complex ⟶ V) [QuasiIso π] : IsPseudoCoherentComplex B V := by
  intro m
  let e := ComplexShape.embeddingUpIntGE (m - 1)
  let Q := R.complex.stupidTrunc e
  let f := R.complex.ιStupidTrunc e
  have lo (i : ℤ) (hi : i < m - 1) : IsZero (Q.X i) :=
    R.complex.isZero_stupidTrunc_X e i ((ComplexShape.notMem_range_embeddingUpIntGE_iff _ _).mpr hi)
  have iso (i : ℤ) (hi : m - 1 ≤ i) : IsIso (f.f i) := by
    apply R.complex.isIso_ιStupidTrunc_f e (i := (i - (m - 1)).toNat)
    change m - 1 + ((i - (m - 1)).toNat : ℤ) = i
    omega
  have outside (i : ℤ) (hi : i < m - 1 ∨ R.upper < i) : IsZero (Q.X i) := by
    by_cases h : i < m - 1
    · exact lo i h
    have := iso i (by omega)
    exact (R.above i (by omega)).of_iso (asIso (f.f i))
  have fin (i : ℤ) : Module.Finite B (Q.X i) := by
    by_cases h : i < m - 1
    · have := ModuleCat.isZero_iff_subsingleton.mp (lo i h)
      infer_instance
    have := iso i (by omega)
    have := R.finite i
    exact Module.Finite.equiv (asIso (f.f i)).symm.toLinearEquiv
  have proj (i : ℤ) : Module.Projective B (Q.X i) := by
    by_cases h : i < m - 1
    · have := ModuleCat.isZero_iff_subsingleton.mp (lo i h)
      infer_instance
    have := iso i (by omega)
    have := R.projective i
    exact Module.Projective.of_equiv (asIso (f.f i)).symm.toLinearEquiv
  let P : StrictPerfectComplex B := ⟨Q, m - 1, R.upper, outside, fin, proj⟩
  refine ⟨P, DerivedCategory.Q.map (f ≫ π), fun i hi => ?_⟩
  have hf : QuasiIsoAt f i := by
    rw [quasiIsoAt_iff' f (i - 1) i (i + 1) (ComplexShape.prev_eq' _ (by
      change i - 1 + 1 = i
      omega)) (ComplexShape.next_eq' _ rfl)]
    let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} B) (.up ℤ)
      (i - 1) i (i + 1)).map f
    have : IsIso g.τ₁ := iso (i - 1) (by omega)
    have : IsIso g.τ₂ := iso i (by omega)
    have : IsIso g.τ₃ := iso (i + 1) (by omega)
    exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono g
  apply (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i) (f ≫ π)).mpr
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (by infer_instance)

private lemma tensorExact {l : ℤ}
    (ht : ∀ (M : ModuleCat.{u} A) (i : ℤ), i < l → (restrictedTensorComplex α R M).ExactAt i)
    (i j k : ℤ) (hj : j < l) (hi : i + 1 = j) (hk : j + 1 = k) (M : ModuleCat.{u} A) :
    Function.Exact (((ModuleCat.restrictScalars α.hom).map (R.complex.d i j)).hom.rTensor M)
      (((ModuleCat.restrictScalars α.hom).map (R.complex.d j k)).hom.rTensor M) := by
  have he := ht M j hj
  rw [HomologicalComplex.exactAt_iff' _ i j k (ComplexShape.prev_eq' _ hi)
    (ComplexShape.next_eq' _ hk), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at he
  exact he

private lemma projectionQuasiIso {l : ℤ}
    (ht : ∀ (M : ModuleCat.{u} A) (i : ℤ), i < l → (restrictedTensorComplex α R M).ExactAt i) :
    QuasiIso (R.complex.πTruncGE l) := by
  rw [CochainComplex.quasiIso_πTruncGE_iff, CochainComplex.isGE_iff]
  intro i hi
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1)
    (ComplexShape.prev_eq' _ (show i - 1 + 1 = i by omega)) (ComplexShape.next_eq' _ rfl),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  let F := ModuleCat.restrictScalars α.hom
  exact Module.FaithfullyFlat.rTensor_reflects_exact A A
    (F.map (R.complex.d (i - 1) i)).hom (F.map (R.complex.d i (i + 1))).hom
    (tensorExact R ht _ i _ hi (by omega) rfl (ModuleCat.of A A))

private lemma bottomTerm (h : RingHom.Flat α.hom) {l : ℤ}
    (ht : ∀ (M : ModuleCat.{u} A) (i : ℤ), i < l → (restrictedTensorComplex α R M).ExactAt i) :
    Module.FinitePresentation B (R.complex.opcycles l) ∧
      Module.Flat A ((ModuleCat.restrictScalars α.hom).obj (R.complex.opcycles l)) := by
  let F := ModuleCat.restrictScalars α.hom
  let S := R.complex.sc l
  let j := (ComplexShape.up ℤ).prev l
  have hj : j + 1 = l := by
    have he : j = l - 1 := ComplexShape.prev_eq' _ (show l - 1 + 1 = l by omega)
    omega
  have ep : Function.Surjective S.pOpcycles := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have ex : Function.Exact S.f S.pOpcycles := S.moduleCat_pOpcycles_eq_zero_iff
  have := R.projective l
  constructor
  · have := R.finite j
    have := R.finite l
    have : Module.FinitePresentation B S.X₂ :=
      Module.finitePresentation_of_projective B (R.complex.X l)
    apply Module.finitePresentation_of_surjective S.pOpcycles.hom ep
    rw [ex.linearMap_ker_eq]
    exact Submodule.fg_range (R.complex.d j l).hom
  · have : Module.Flat A (F.obj S.X₂) := flat_restrict_of_projective h (R.complex.X l)
    apply Module.Flat.of_exact_rTensor (F.map (R.complex.d (j - 1) j)).hom
      (F.map S.f).hom (F.map S.pOpcycles).hom ep ex
    intro M _ _
    exact tensorExact R ht (j - 1) j l (by omega) (by omega) hj (ModuleCat.of A M)

private lemma presentation (h : RingHom.Flat α.hom) {l : ℤ}
    (ht : ∀ (M : ModuleCat.{u} A) (i : ℤ), i < l → (restrictedTensorComplex α R M).ExactAt i) :
    ∃ V : RelativePerfectComplex α, ∃ π : R.complex ⟶ V.complex, QuasiIso π := by
  let V := R.complex.truncGE l
  let F := ModuleCat.restrictScalars α.hom
  have lo (i : ℤ) (hi : i < l) : IsZero (V.X i) := V.isZero_of_isStrictlyGE l i hi
  have outside (i : ℤ) (hi : i < l ∨ max l R.upper < i) : IsZero (V.X i) := by
    rcases hi with hi | hi
    · exact lo i hi
    · exact (R.above i (by omega)).of_iso (R.complex.truncGEXIso l i (by omega))
  have term (i : ℤ) : Module.FinitePresentation B (V.X i) ∧ Module.Flat A (F.obj (V.X i)) := by
    rcases lt_trichotomy i l with hi | rfl | hi
    · have := ModuleCat.isZero_iff_subsingleton.mp (lo i hi)
      have := ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero (lo i hi))
      exact ⟨inferInstance, inferInstance⟩
    · obtain ⟨hfp, hf⟩ := bottomTerm R h ht
      let e := R.complex.truncGEXIsoOpcycles i
      exact ⟨Module.FinitePresentation.of_equiv e.symm.toLinearEquiv,
        Module.Flat.of_linearEquiv (F.mapIso e).toLinearEquiv⟩
    · have := R.finite i
      have := R.projective i
      have := Module.finitePresentation_of_projective B (R.complex.X i)
      have := flat_restrict_of_projective h (R.complex.X i)
      let e := R.complex.truncGEXIso l i hi
      exact ⟨Module.FinitePresentation.of_equiv e.symm.toLinearEquiv,
        Module.Flat.of_linearEquiv (F.mapIso e).toLinearEquiv⟩
  have hπ := projectionQuasiIso R ht
  exact ⟨⟨V, l, max l R.upper, outside, fun i => (term i).1, fun i => (term i).2,
    pseudoCoherent_of_resolution R (R.complex.πTruncGE l)⟩, R.complex.πTruncGE l, hπ⟩

end Truncation

private lemma associatedIso {B : CommRingCat.{u}} {K V : CochainComplex (ModuleCat.{u} B) ℤ}
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} (J : AffineEtaleModuleSource O B)
    (f : K ⟶ V) [QuasiIso f] :
    Nonempty (associatedEtaleDerived J K ≅ associatedEtaleDerived J V) := by
  let g := (J.functor.mapHomologicalComplex (.up ℤ)).map f
  have hg : QuasiIso g := by unfold g; infer_instance
  have hi : IsIso (DerivedCategory.Q.map g) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mpr hg
  exact ⟨@asIso _ _ _ _ (DerivedCategory.Q.map g) hi⟩

/-- Both space criteria use the same native X_T object, actual chart restrictions and native A-Tor complexes. -/
public theorem native_space_relative_perfect_criterion
    (O : ∀ S : Scheme.{u}, EtaleStructureSource S) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (R : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u})
    (T : MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies.FamilyTest D)
    (E : Derived (familySpace D T)) :
    MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations.IsCanonicalRelativelyPerfect
      L J R D T E ↔
      MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations.IsRelativelyPerfect
        L J R D T E := by
  constructor
  · intro H U x
    obtain ⟨C, f, hx, K, ⟨P, l, _, hP⟩, ⟨e⟩⟩ := H U x
    obtain ⟨V, π, hπ⟩ := presentation P C.coefficient_flat (l := l) (fun M i hi =>
      (HomologicalComplex.exactAt_iff_isZero_homology _ i).mpr (hP M i (.inl hi)))
    have := P.quasiIso
    obtain ⟨a⟩ := associatedIso (J C.B) P.augmentation
    obtain ⟨b⟩ := associatedIso (J C.B) π
    exact ⟨C, f, hx, V, ⟨e ≪≫ a.symm ≪≫ b⟩⟩
  · intro H U x
    obtain ⟨C, f, hx, V, e⟩ := H U x
    obtain ⟨P, hP⟩ := V.exists_resolution_with_bounds C.coefficient_flat
    exact ⟨C, f, hx, V.complex, ⟨P, V.lower, V.upper, fun M i hi =>
      (hP M i hi).isZero_homology⟩, e⟩

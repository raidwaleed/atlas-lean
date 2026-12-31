/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor
import MathlibExt.RingTheory.RegularLocalRing.FormallySmooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.Data.Set.Card

/-!
# The strata of a simple normal crossing divisor are smooth

Let `E` be a simple normal crossing divisor on a smooth variety `X` over a field `k` of
characteristic zero, in the sense of `IsSNCDivisor`. For a finite set `S` of irreducible
components of `E`, the closed subscheme `componentIntersectionIdeal E S` is their scheme-theoretic
intersection, which is cut out by the sum of their ideal sheaves. It is smooth over `k`
(`IsSNCDivisor.smooth_componentIntersectionIdeal`). The strata of `E` are the connected components
of these intersections, so they are smooth too. For `S = ∅` the intersection is `X` itself.

* At a closed point `x` of the intersection, the definition of a simple normal crossing divisor
  gives a regular system of parameters `z₁, …, zₙ` of the local ring of `X` at `x` such that each
  component in `S` is cut out by one of the `zᵢ` near `x`, distinct components by distinct `zᵢ`.
  The local ring of the intersection at `x` is the quotient by these parameters, and the quotient
  of a Noetherian local ring by some of the parameters of a regular system is regular.
* In characteristic zero, a regular local ring of a finitely generated algebra is formally smooth
  (`MathlibExt.RingTheory.formallySmooth_of_isRegularLocalRing`), so the intersection is smooth
  over `k` on a neighbourhood of every closed point.
* The points at which the intersection is not smooth form a closed subset. A nonempty closed subset
  of a quasi-compact scheme contains a closed point, so this subset is empty.

For a single parameter, the regularity of the quotient is a case of
`IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite IsLocalRing
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.NormalCrossingsModels
universe u
namespace MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor

-- In a Noetherian local ring with a regular system of parameters `z`, the quotient by the
-- parameters with indices in `T` is a regular local ring.
private theorem isRegularLocalRing_quotient_span_image {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hn : ringKrullDim R = n)
    (T : Set (Fin n)) : IsRegularLocalRing (R ⧸ Ideal.span (z '' T)) := by
  classical
  let I := Ideal.span (z '' T)
  have hzm (i : Fin n) : z i ∈ maximalIdeal R := hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hI : I ≤ maximalIdeal R := Ideal.span_le.2 (by
    rintro _ ⟨i, -, rfl⟩
    exact hzm i)
  have hItop : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hItop
  have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  -- the maximal ideal of the quotient is spanned by the other parameters
  let t : Set (R ⧸ I) := (Ideal.Quotient.mk I ∘ z) '' Tᶜ
  have hmax : maximalIdeal (R ⧸ I) = Ideal.span t := by
    have h₁ : (maximalIdeal R).map (Ideal.Quotient.mk I) = Ideal.span t := by
      rw [← hz, Ideal.map_span]
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hi : i ∈ T
        · rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_image_of_mem z hi))]
          exact zero_mem _
        · exact Ideal.subset_span ⟨i, hi, rfl⟩
      · rintro _ ⟨i, -, rfl⟩
        exact Ideal.subset_span ⟨z i, ⟨i, rfl⟩, rfl⟩
    rw [← h₁]
    have h₂ : (maximalIdeal R).map (Ideal.Quotient.mk I) ≠ ⊤ := by
      intro h
      have h₃ := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (maximalIdeal R)
      rw [h, Ideal.comap_top, Ideal.mk_ker, sup_eq_left.2 hI] at h₃
      exact (maximalIdeal.isMaximal R).ne_top h₃.symm
    refine le_antisymm (fun y hy ↦ ?_) (IsLocalRing.le_maximalIdeal h₂)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun ha ↦
      (mem_maximalIdeal _).1 hy (ha.map _))
  have hspan : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n - T.ncard := by
    rw [hmax]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- the dimension drops by at most the number of parameters
  have hdim := ringKrullDim_le_ringKrullDim_quotient_add_encard (z '' T) (by
    rw [ringJacobson_eq_maximalIdeal]
    rintro _ ⟨i, -, rfl⟩
    exact hzm i)
  have henc : (z '' T).encard ≤ T.ncard := by
    rw [(Set.toFinite T).cast_ncard_eq]
    exact Set.encard_image_le z T
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ I) = d := by
    have h₁ := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)
    have h₂ : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := ringKrullDim_nonneg_of_nontrivial
    generalize ringKrullDim (R ⧸ I) = e at h₁ h₂
    induction e using WithBot.recBotCoe with
    | bot => exact absurd h₂ (by simp)
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        exfalso
        have h₃ : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤
            (((maximalIdeal (R ⧸ I)).spanFinrank : ℕ∞) : WithBot ℕ∞) := h₁
        exact (ENat.natCast_ne_top _) (top_le_iff.1 (WithBot.coe_le_coe.1 h₃))
      | coe m => exact ⟨m, rfl⟩
  rw [hn, hd] at hdim
  have h₃ : (n : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) + (T.ncard : WithBot ℕ∞) := by
    refine hdim.trans (add_le_add (le_refl _) ?_)
    exact_mod_cast henc
  have h₄ : n ≤ d + T.ncard := by exact_mod_cast h₃
  rw [hd]
  exact_mod_cast hspan.trans (by omega)

-- The local ring at a prime `q` of a quotient `A ⧸ J` is a quotient of a localization `R` of `A`
-- at the prime under `q`.
private theorem nonempty_ringEquiv_localization {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] (J : Ideal A) (q : Ideal (A ⧸ J)) [q.IsPrime] (P : Ideal A) [P.IsPrime]
    (hP : P = q.comap (Ideal.Quotient.mk J)) [IsLocalization.AtPrime R P] :
    Nonempty (R ⧸ J.map (algebraMap A R) ≃+* Localization.AtPrime q) := by
  subst hP
  let p := q.comap (Ideal.Quotient.mk J)
  let φ := Localization.localRingHom p q (Ideal.Quotient.mk J) rfl
  have hφ : Function.Surjective φ :=
    RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective q inferInstance
  have hT : p.primeCompl.map (Ideal.Quotient.mk J) = q.primeCompl := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨?_, fun h ↦ ⟨x, h, rfl⟩⟩
    rintro ⟨z, hz, h⟩
    exact h ▸ hz
  have hker : RingHom.ker φ = J.map (algebraMap A (Localization.AtPrime p)) := by
    refine (IsLocalization.ker_map (Localization.AtPrime q) _ hT).trans ?_
    rw [Ideal.mk_ker]
  let e₁ : Localization.AtPrime p ≃ₐ[A] R := IsLocalization.algEquiv p.primeCompl _ _
  have hJ : J.map (algebraMap A (Localization.AtPrime p)) =
      (J.map (algebraMap A R)).map e₁.symm.toRingEquiv.toRingHom := by
    rw [Ideal.map_map]
    congr 1
    ext a
    exact (e₁.symm.commutes a).symm
  exact ⟨(Ideal.quotientEquiv _ _ e₁.symm.toRingEquiv hJ).trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ))⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

-- The map from the field to the functions on an open subset.
private noncomputable def scalars (U : X.Opens) : k →+* Γ(X, U) :=
  ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

-- The functions on an affine open subset of a scheme locally of finite type over a field are a
-- finitely generated algebra.
private theorem finiteType_scalars [LocallyOfFiniteType (X ↘ Spec (.of k))] {U : X.Opens}
    (hU : IsAffineOpen U) : (scalars (k := k) U).FiniteType :=
  RingHom.finiteType_respectsIso.2 _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (X ↘ Spec (.of k)) ‹_›
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top)

-- The chart of the closed subscheme of `I` over an affine open subset `U`, over the field.
private theorem subschemeCover_comp_hom (I : X.IdealSheafData) (U : X.affineOpens) :
    I.subschemeCover.f U ≫ I.subschemeι ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (I.ideal U)).comp (scalars U.1))) := by
  have hj : I.subschemeCover.f U ≫ I.subschemeι ≫ (X ↘ Spec (.of k)) =
      Spec.map ((X ↘ Spec (.of k)).appLE ⊤ U.1 le_top ≫
        CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫
        (isAffineOpen_top (Spec (.of k))).fromSpec := by
    rw [Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec (X ↘ Spec (.of k)) _ U.2 le_top,
      ← Category.assoc, ← Category.assoc, ← Scheme.IdealSheafData.glueDataObjι_ι,
      ← Scheme.IdealSheafData.subschemeCover_map_subschemeι]
    rfl
  rw [hj, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

-- The ideal which an ideal sheaf generates in a local ring does not depend on the affine open
-- subset.
private theorem map_germ_ideal (I : X.IdealSheafData) {x : X} {U V : X.affineOpens}
    (hU : x ∈ U.1) (hV : x ∈ V.1) :
    (I.ideal U).map (X.presheaf.germ U.1 x hU).hom =
      (I.ideal V).map (X.presheaf.germ V.1 x hV).hom := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((U.1 ⊓ V.1 : X.Opens) : Set X) from ⟨hU, hV⟩) (U.1 ⊓ V.1).isOpen
  have h (U' : X.affineOpens) (hU' : x ∈ U'.1) (hWU : (W : Set X) ⊆ U'.1) :
      (I.ideal U').map (X.presheaf.germ U'.1 x hU').hom =
        (I.ideal ⟨W, hW⟩).map (X.presheaf.germ W x hxW).hom := by
    have hle : (⟨W, hW⟩ : X.affineOpens) ≤ U' := hWU
    rw [← I.map_ideal hle, Ideal.map_map, ← CommRingCat.hom_comp]
    congr 2
    exact (X.presheaf.germ_res _ x hxW).symm
  rw [h U hU (fun y hy ↦ (hWUV hy).1), h V hV (fun y hy ↦ (hWUV hy).2)]

/-- **The strata of a simple normal crossing divisor are smooth.** Let `k` be a field of
characteristic zero, `X` a scheme over `k` and `E` a simple normal crossing divisor on `X`
(`IsSNCDivisor`), so that `X` is a smooth variety over `k`. For every finite set `S` of irreducible
components of `E`, their scheme-theoretic intersection, the closed subscheme cut out by the sum of
their ideal sheaves (`componentIntersectionIdeal E S`), is smooth over `k`.

The strata of `E`, the connected components of these intersections, are therefore smooth. For
`S = ∅` the intersection is `X`. -/
theorem IsSNCDivisor.smooth_componentIntersectionIdeal [CharZero k] {E : X.IdealSheafData}
    (hE : IsSNCDivisor k X E) (S : Finset (irreducibleComponents E.subscheme)) :
    Smooth ((componentIntersectionIdeal E S).subschemeι ≫ (X ↘ Spec (.of k))) := by
  classical
  obtain ⟨hvar, -, -, -, hcoord⟩ := hE
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := hvar.locallyOfFiniteType
  have : QuasiCompact (X ↘ Spec (.of k)) := hvar.quasiCompact
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  set I := componentIntersectionIdeal E S
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  have : LocallyOfFinitePresentation (I.subschemeι ≫ (X ↘ Spec (.of k))) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  by_contra hne
  obtain ⟨w, hw, hwcl⟩ := ((I.subschemeι ≫ (X ↘ Spec (.of k))).smoothLocus.isOpen.isClosed_compl
    ).exists_closed_singleton (by
      rw [Set.nonempty_compl]
      exact fun h ↦ hne (SetLike.coe_injective (h.trans Opens.coe_top.symm)))
  refine hw ?_
  -- the point `x` of `X` and the coordinates there
  set x := I.subschemeι w with hxw
  have hxcl : IsClosed ({x} : Set X) := by
    have h := I.subschemeι.isClosedEmbedding.isClosedMap _ hwcl
    rwa [Set.image_singleton] at h
  obtain ⟨n, z, ⟨hz, hn⟩, c, -, hcut⟩ := hcoord x hxcl
  have hxI : x ∈ (I.support : Set X) := by
    rw [← I.range_subschemeι]
    exact ⟨w, rfl⟩
  have hxC (C : irreducibleComponents E.subscheme) (hC : C ∈ S) :
      x ∈ (componentIdeal E C).support :=
    Scheme.IdealSheafData.support_antitone
      (le_iSup₂ (f := fun C (_ : C ∈ S) ↦ componentIdeal E C) C hC) hxI
  let c' : S → Fin n := fun C ↦ c ⟨C.1, hxC C.1 C.2⟩
  -- an affine chart around `x`
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  let J := I.ideal U'
  -- the ideal of the intersection in the local ring at `x`
  have hJ : J.map (X.presheaf.germ U x hxU).hom = Ideal.span (z '' Set.range c') := by
    have h₁ : I = ⨆ C : S, componentIdeal E C.1 := iSup_subtype'
    have h₂ : J = ⨆ C : S, (componentIdeal E C.1).ideal U' := by
      change I.ideal U' = _
      rw [h₁, Scheme.IdealSheafData.ideal_iSup, iSup_apply]
    rw [h₂, Ideal.map_iSup, ← Set.range_comp, ← Set.iUnion_singleton_eq_range, Ideal.span_iUnion]
    refine iSup_congr fun C ↦ ?_
    obtain ⟨V, hxV, fV, hfV, hV⟩ := hcut ⟨C.1, hxC C.1 C.2⟩
    rw [map_germ_ideal (U := U') _ hxU hxV, hV, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext a
    simp only [Set.mem_range, Function.comp_apply, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, ?_⟩⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      exact hfV 0
    · rw [h]
      exact hfV 0
  -- the chart of the intersection over `U`, and the point `q` of it over `w`
  obtain ⟨j, hjdef⟩ : ∃ j : Spec (.of (Γ(X, U) ⧸ J)) ⟶ I.subscheme,
      j = I.subschemeCover.f U' := ⟨_, rfl⟩
  have : IsOpenImmersion j := hjdef ▸ I.subschemeCover.map_prop U'
  have hrange : Set.range j = I.subschemeι ⁻¹' U := hjdef ▸
    congrArg (fun V : I.subscheme.Opens ↦ (V : Set I.subscheme))
      (I.opensRange_subschemeCover_map U')
  have hjι : j ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ hU.fromSpec :=
    hjdef ▸ (I.subschemeCover_map_subschemeι U').trans (I.glueDataObjι_ι U')
  have hjg : j ≫ I.subschemeι ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (scalars (k := k) U))) :=
    hjdef ▸ subschemeCover_comp_hom I U'
  have hwj : w ∈ Set.range j := by
    rw [hrange]
    exact hxU
  obtain ⟨q, hq⟩ := hwj
  have hP : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal = q.asIdeal.comap (Ideal.Quotient.mk J) := by
    have h₂ : hU.fromSpec (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) q) = x := by
      rw [hxw, ← hq]
      exact (congrArg (fun φ : _ ⟶ X ↦ φ q) hjι).symm
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    have h₃ := hU.fromSpec.isOpenEmbedding.injective
      ((hU.fromSpec_primeIdealOf ⟨x, hxU⟩).trans h₂.symm)
    rw [h₃]
    rfl
  -- the local ring at `q` is regular
  let A := Γ(X, U)
  let Q : Ideal (A ⧸ J) := q.asIdeal
  have : Q.IsPrime := q.isPrime
  let R := X.presheaf.stalk x
  let : Algebra A R := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization.AtPrime R (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨e⟩ := nonempty_ringEquiv_localization (R := R) J Q _ hP
  have hreg : IsRegularLocalRing (R ⧸ J.map (algebraMap A R)) := by
    have h : J.map (algebraMap A R) = Ideal.span (z '' Set.range c') := hJ
    rw [h]
    exact isRegularLocalRing_quotient_span_image z hz hn _
  have : IsRegularLocalRing (Localization.AtPrime Q) := hreg.of_ringEquiv e
  -- the quotient is smooth over the field at `Q`
  let := (scalars (k := k) U).toAlgebra
  have : Algebra.FiniteType k A := finiteType_scalars hU
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have : Algebra.FinitePresentation k (A ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallySmooth k (Localization.AtPrime Q) :=
    MathlibExt.RingTheory.formallySmooth_of_isRegularLocalRing (F := k) Q
  have : Algebra.IsSmoothAt k Q := this
  obtain ⟨h, hh, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k Q
  -- a basic open subset of the chart on which the intersection is smooth
  let p := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ J) (Localization.Away h)))
  have hpg : Smooth ((p ≫ j) ≫ I.subschemeι ≫ (X ↘ Spec (.of k))) := by
    rw [Category.assoc, hjg, ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2 hsm
  have h₁ := ((p ≫ j) ≫ I.subschemeι ≫ (X ↘ Spec (.of k))).smoothLocus_eq_top
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at h₁
  obtain ⟨q', hq'⟩ : q ∈ Set.range p := by
    change q ∈ Set.range (PrimeSpectrum.comap (algebraMap (A ⧸ J) (Localization.Away h)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away h) h]
    exact hh
  have h₂ : q' ∈ ((⊤ : (Spec (.of (Localization.Away h))).Opens) : Set _) := trivial
  rw [← h₁] at h₂
  rw [← hq, ← hq']
  exact h₂

end MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.SchemeModuleLinear
public import MathlibExt.AlgebraicGeometry.Variety
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Order.KrullDimension
import MathlibExt.AlgebraicGeometry.Modules.ZeroSchemeSupport
import MathlibExt.RingTheory.Ideal.HeightMapQuotientMk
import MathlibExt.RingTheory.Smooth.GeneralCombination
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Bertini's theorem in characteristic zero

Let `X` be a smooth scheme of finite type over a field `k` of characteristic zero, `L` a line bundle
on `X`, and `W` a finite-dimensional vector space of global sections of `L`. The zero scheme of a
section `s` is `Scheme.Modules.zeroScheme s`. For a general section in `W`, it is smooth over `k` at
its points which are not common zeros of the sections in `W`.

A statement holds for a general section in `W` if it holds for all sections in a nonempty Zariski
open subset of `W`. The theorems give this subset by a polynomial `P` over `k` in the coordinates
with respect to a basis of `W`: it consists of the sections at which `P` does not vanish, and there
is such a section.

* `exists_forall_smooth_zeroScheme_of_notMem_baseLocus`: this statement for a smooth and
  quasi-compact scheme over `k`.
* `exists_forall_smooth_zeroScheme_of_notMem_baseLocus_complex`: the classical form, for a smooth
  variety over the complex numbers and a linear system without fixed components.
* `exists_forall_smooth_zeroScheme`: if the sections in `W` have no common zero, the zero scheme of
  a general section in `W` is smooth over `k`, and of codimension one in `X` at each of its points.

Codimension one at a point is expressed by the dimensions of the two local rings. The local ring of
`X` is a domain, so the local equation of the section is then not a zero divisor.

Near a point which is not a common zero, one of the sections of a basis of `W` is a frame of `L`. In
this frame the sections become functions, and one of them is the function `1`. So the statement on
an affine open subset is that of `MathlibExt.RingTheory.exists_forall_smooth_quotient_sum_smul`, and
finitely many such subsets cover the complement of the set of common zeros.

The zero schemes of the sections in `W` are the fibres of the universal divisor of the Stacks
project, Situation 33.47.2. Lemma 33.47.3 there is another form of the theorem: it holds over any
field, but it assumes that the sections in `W` have no common zero and define an immersion of `X`
into a projective space. It is not proved here. Without this assumption, the theorem fails in
characteristic `p > 0`: over an algebraically closed field, every linear combination of the sections
`x^p` and `y^p` on the projective line is the `p`-th power of a linear form.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 0FD4, Situation 33.47.2 and
  Lemma 33.47.3)][stacks-project]
* [S. L. Kleiman, *Bertini and his two fundamental theorems* (Theorem (4.1),
  p. 16)][kleiman1997bertini] (not read; unverified).
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (IsLineBundle)
open MathlibExt.AlgebraicGeometry.SchemeModuleLinear
open MathlibExt.RingTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

attribute [local instance] modulesLinear

-- The map from the field to the functions on an open subset.
private noncomputable def scalars (U : X.left.Opens) : k →+* Γ(X.left, U) :=
  baseRingToSections k X (op U)

variable {X} {L : X.left.Modules}

private theorem smul_app (c : k) (s : 𝟙_ X.left.Modules ⟶ L) (U : X.left.Opens)
    (m : Γ(𝟙_ X.left.Modules, U)) : (c • s).app U m = scalars X U c • s.app U m := by
  have h : c • s = s ≫ (baseRingToCenter k X c).app L :=
    CategoryTheory.Linear.smulOfRingMorphism_smul_eq' (baseRingToCenter k X) c s
  rw [h]
  rfl

private theorem sum_smul_app {ι : Type*} (t : Finset ι) (c : ι → k)
    (x : ι → (𝟙_ X.left.Modules ⟶ L)) (U : X.left.Opens) (m : Γ(𝟙_ X.left.Modules, U)) :
    (∑ i ∈ t, c i • x i).app U m = ∑ i ∈ t, scalars X U (c i) • (x i).app U m := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, ← smul_app]
    rfl

private theorem scalars_eq (U : X.left.Opens) : scalars X U =
    (X.hom.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
  ext c
  have h : (X.hom.appLE ⊤ U le_top) = X.hom.app ⊤ ≫ X.left.presheaf.map (homOfLE le_top).op := rfl
  rw [h]
  rfl

-- The functions on an affine open subset of a smooth scheme over a field are a smooth algebra.
private theorem smooth_scalars [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    (scalars X U).Smooth := by
  rw [scalars_eq]
  exact RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    (X.hom.smooth_appLE (isAffineOpen_top _) hU le_top)

-- Where a section `s` is an isomorphism, its value at `1` is a frame.
private theorem isFrameOn_of_le_isoLocus {s : 𝟙_ X.left.Modules ⟶ L} {U : X.left.Opens}
    (h : U ≤ isoLocus s) : IsFrameOn (s.app U (toUnitSection U 1)) U := fun W hW hW' ↦ by
  have h₁ := (le_isoLocus_iff.1 h) W hW
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp h₁
  have h₂ : toUnitSection W g = g • toUnitSection W 1 :=
    congrArg (toUnitSection W) (mul_one g).symm
  have h₃ := ConcreteCategory.congr_hom (s.mapPresheaf.naturality (homOfLE hW).op)
    (toUnitSection U 1)
  have h₄ : s.app W (toUnitSection W 1) =
      L.presheaf.map (homOfLE hW).op (s.app U (toUnitSection U 1)) := by
    refine Eq.trans (congrArg (s.app W) ?_) h₃
    exact (map_one (X.left.presheaf.map (homOfLE hW).op).hom).symm
  refine (congrArg (s.app W) h₂).trans ((Hom.app_smul s g _).trans ?_)
  rw [h₄]

-- The closed subscheme of an ideal sheaf `I` is smooth over the field on an affine open subset `U`
-- of `X`, if the functions on `U` modulo `I` are a smooth algebra.
private theorem smooth_subscheme_of_quotient (I : X.left.IdealSheafData) (U : X.left.affineOpens)
    (J : Ideal Γ(X.left, U.1)) (hJ : I.ideal U = J)
    (h : ((Ideal.Quotient.mk J).comp (scalars X U.1)).Smooth) :
    Smooth ((I.subschemeι ⁻¹ᵁ U.1).ι ≫ I.subschemeι ≫ X.hom) := by
  subst hJ
  let j := I.subschemeCover.f U
  have : IsOpenImmersion j := I.subschemeCover.map_prop U
  have hj : j ≫ I.subschemeι ≫ X.hom =
      Spec.map (X.hom.appLE ⊤ U.1 le_top ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫
        (isAffineOpen_top (Spec (.of k))).fromSpec := by
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec X.hom _ U.2 le_top,
      ← Category.assoc, ← Category.assoc, ← Scheme.IdealSheafData.glueDataObjι_ι,
      ← Scheme.IdealSheafData.subschemeCover_map_subschemeι]
    rfl
  have h₁ : Smooth (Spec.map (X.hom.appLE ⊤ U.1 le_top ≫
      CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    have h₂ := RingHom.Smooth.respectsIso.2 _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv h
    rw [scalars_eq] at h₂
    refine (congrArg RingHom.Smooth (RingHom.ext fun c ↦ ?_)).mp h₂
    exact congrArg (fun a ↦ Ideal.Quotient.mk (I.ideal U) ((X.hom.appLE ⊤ U.1 le_top).hom a))
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).hom_inv_id c)
  have h₃ : Smooth (j ≫ I.subschemeι ≫ X.hom) := by
    rw [hj, IsAffineOpen.fromSpec_top]
    exact MorphismProperty.comp_mem @Smooth _ _ h₁ inferInstance
  have h₄ : Smooth (j.opensRange.ι ≫ I.subschemeι ≫ X.hom) := by
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    exact smooth_comp _ _
  have h₅ : j.opensRange = I.subschemeι ⁻¹ᵁ U.1 := I.opensRange_subschemeCover_map U
  exact h₅ ▸ h₄

private theorem ringKrullDim_stalk_Spec (R : CommRingCat.{u}) (w : PrimeSpectrum R) :
    ringKrullDim ((Spec R).presheaf.stalk w) = ringKrullDim (Localization.AtPrime w.asIdeal) := by
  let F := (Spec.structureSheaf R).presheaf.stalk w
  exact ringKrullDim_eq_of_ringEquiv (IsLocalization.algEquiv w.asIdeal.primeCompl F _).toRingEquiv

-- The local rings of the closed subscheme of `I` over an affine open subset `U`.
private theorem exists_ringKrullDim_stalk_eq (I : X.left.IdealSheafData) (U : X.left.affineOpens)
    (J : Ideal Γ(X.left, U.1)) (hJ : I.ideal U = J) (z : I.subscheme)
    (hz : I.subschemeι z ∈ U.1) :
    ∃ (q : Ideal (Γ(X.left, U.1) ⧸ J)) (_ : q.IsPrime),
      ringKrullDim (I.subscheme.presheaf.stalk z) = ringKrullDim (Localization.AtPrime q) ∧
      ringKrullDim (X.left.presheaf.stalk (I.subschemeι z)) =
        ringKrullDim (Localization.AtPrime (q.comap (Ideal.Quotient.mk J))) := by
  subst hJ
  let j := I.subschemeCover.f U
  have : IsOpenImmersion j := I.subschemeCover.map_prop U
  have h₅ : j.opensRange = I.subschemeι ⁻¹ᵁ U.1 := I.opensRange_subschemeCover_map U
  obtain ⟨w, rfl⟩ : z ∈ Set.range j := h₅.ge hz
  let v := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) w
  have hv : I.subschemeι (j w) = U.2.fromSpec v := by
    have h : j ≫ I.subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec :=
      (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)
    exact congrArg (fun φ : _ ⟶ X.left ↦ φ w) h
  refine ⟨w.asIdeal, w.isPrime, ?_, ?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv (asIso (j.stalkMap w)).commRingCatIsoToRingEquiv).trans
      (ringKrullDim_stalk_Spec _ w)
  · refine (congrArg (fun x ↦ ringKrullDim (X.left.presheaf.stalk x)) hv).trans ?_
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    exact (ringKrullDim_eq_of_ringEquiv
      (asIso (U.2.fromSpec.stalkMap v)).commRingCatIsoToRingEquiv).trans
      (ringKrullDim_stalk_Spec _ v)

-- The coefficients of finitely many sections with respect to a frame.
private theorem exists_coefficients {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrameOn e U)
    {ι : Type*} (x : ι → (𝟙_ X.left.Modules ⟶ L)) :
    ∃ f : ι → Γ(X.left, U), ∀ i, (x i).app U (toUnitSection U 1) = f i • e := by
  choose f hf using fun i ↦ (he le_rfl le_rfl).2 ((x i).app U (toUnitSection U 1))
  refine ⟨f, fun i ↦ (hf i).symm.trans (congrArg (f i • ·) ?_)⟩
  exact ConcreteCategory.congr_hom (L.presheaf.map_id (op U)) e

private theorem sum_smul_app_one {U : X.left.Opens} {e : Γ(L, U)} {ι : Type*} [Fintype ι]
    {x : ι → (𝟙_ X.left.Modules ⟶ L)} {f : ι → Γ(X.left, U)}
    (hf : ∀ i, (x i).app U (toUnitSection U 1) = f i • e) (c : ι → k) :
    (∑ i, c i • x i).app U (toUnitSection U 1) = (∑ i, scalars X U (c i) * f i) • e := by
  rw [sum_smul_app, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hf, smul_smul]

private theorem eq_of_smul_eq_smul {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrameOn e U)
    {a b : Γ(X.left, U)} (h : a • e = b • e) : a = b := by
  refine (he le_rfl le_rfl).1 ?_
  have h₁ : L.presheaf.map (homOfLE (le_refl U)).op e = e :=
    ConcreteCategory.congr_hom (L.presheaf.map_id (op U)) e
  dsimp only
  rw [h₁]
  exact h

-- If a linear combination of sections of a line bundle does not vanish at a point, one of the
-- sections does not vanish there.
private theorem exists_mem_isoLocus_of_sum (hL : IsLineBundle L) {ι : Type*} [Fintype ι] {c : ι → k}
    {x : ι → (𝟙_ X.left.Modules ⟶ L)} {z : X.left} (hz : z ∈ isoLocus (∑ i, c i • x i)) :
    ∃ i, z ∈ isoLocus (x i) := by
  by_contra! h
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hle⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open hz (isoLocus _).isOpen
  have he := isFrameOn_of_le_isoLocus (U := U) hle
  obtain ⟨f, hf⟩ := exists_coefficients he x
  have hsum : ∑ i, scalars X U (c i) * f i = 1 :=
    eq_of_smul_eq_smul he ((sum_smul_app_one hf c).symm.trans (one_smul _ _).symm)
  have hg (i : ι) : X.left.presheaf.germ U z hzU (f i) ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk z) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← X.left.mem_basicOpen]
    intro h'
    have h₁ : z ∈ (zeroSchemeIdeal (x i)).support := (support_zeroSchemeIdeal hL (x i)).ge (h i)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hzU,
      Internal.ideal_zeroSchemeIdeal_eq_span_singleton hL _ ⟨U, hU⟩ he (hf i),
      Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at h₁
    exact h₁ h'
  refine (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top (?_ :
    (1 : X.left.presheaf.stalk z) ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk z))
  rw [← map_one (X.left.presheaf.germ U z hzU).hom, ← hsum, map_sum]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (hg i)

variable [CharZero k] [Smooth X.hom]

-- The zero scheme of a general combination of sections, over an affine open subset on which one of
-- the sections does not vanish.
private theorem exists_polynomial_of_chart (hL : IsLineBundle L) {ι : Type*} [Fintype ι]
    (x : ι → (𝟙_ X.left.Modules ⟶ L)) (U : X.left.affineOpens) {i₀ : ι}
    (h : U.1 ≤ isoLocus (x i₀)) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c P ≠ 0 →
      Smooth (((zeroSchemeIdeal (∑ i, c i • x i)).subschemeι ⁻¹ᵁ U.1).ι ≫
        (zeroSchemeIdeal (∑ i, c i • x i)).subschemeι ≫ X.hom) ∧
      ∀ z : zeroScheme (∑ i, c i • x i), (zeroSchemeIdeal (∑ i, c i • x i)).subschemeι z ∈ U.1 →
        ringKrullDim ((zeroScheme (∑ i, c i • x i)).presheaf.stalk z) + 1 =
          ringKrullDim (X.left.presheaf.stalk
            ((zeroSchemeIdeal (∑ i, c i • x i)).subschemeι z)) := by
  let _ : Algebra k Γ(X.left, U.1) := (scalars X U.1).toAlgebra
  have : Algebra.Smooth k Γ(X.left, U.1) := smooth_scalars U.2
  have : IsNoetherianRing Γ(X.left, U.1) := Algebra.FiniteType.isNoetherianRing k _
  have he := isFrameOn_of_le_isoLocus h
  obtain ⟨f, hf⟩ := exists_coefficients he x
  have hf₀ : f i₀ = 1 := eq_of_smul_eq_smul he ((hf i₀).symm.trans (one_smul _ _).symm)
  obtain ⟨P, hP₀, hP⟩ := exists_forall_smooth_quotient_sum_smul (k := k) f
    ((Ideal.eq_top_iff_one _).2 (hf₀ ▸ Ideal.subset_span ⟨i₀, rfl⟩))
  refine ⟨P, hP₀, fun c hc ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hP c hc
  have hI := Internal.ideal_zeroSchemeIdeal_eq_span_singleton hL (∑ i, c i • x i) U he
    (sum_smul_app_one hf c)
  refine ⟨smooth_subscheme_of_quotient _ U _ hI h₁, fun z hz ↦ ?_⟩
  obtain ⟨q, _, h₃, h₄⟩ := exists_ringKrullDim_stalk_eq _ U _ hI z hz
  let g := ∑ i, scalars X U.1 (c i) * f i
  have hg : g ∈ q.comap (Ideal.Quotient.mk (Ideal.span {g})) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self g)]
    exact q.zero_mem
  have h₅ := Ideal.height_map_quotientMk_span_singleton_add_one _ hg fun r hr _ ↦ h₂ r hr
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h₅
  rw [h₃, h₄, IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.comap (Ideal.Quotient.mk (Ideal.span {g}))),
    ← h₅]
  rfl

-- The zero scheme of a general combination of sections, at the points at which one of the sections
-- does not vanish.
private theorem exists_polynomial [QuasiCompact X.hom] (hL : IsLineBundle L) {ι : Type*} [Fintype ι]
    (x : ι → (𝟙_ X.left.Modules ⟶ L)) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c P ≠ 0 →
      ∀ z : zeroScheme (∑ i, c i • x i),
        (∃ i, (zeroSchemeIdeal (∑ i, c i • x i)).subschemeι z ∈ isoLocus (x i)) →
        (∃ V : (zeroScheme (∑ i, c i • x i)).Opens, z ∈ V ∧
          Smooth (V.ι ≫ (zeroSchemeIdeal (∑ i, c i • x i)).subschemeι ≫ X.hom)) ∧
        ringKrullDim ((zeroScheme (∑ i, c i • x i)).presheaf.stalk z) + 1 =
          ringKrullDim (X.left.presheaf.stalk
            ((zeroSchemeIdeal (∑ i, c i • x i)).subschemeι z)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  let T := {p : X.left.affineOpens × ι // p.1.1 ≤ isoLocus (x p.2)}
  have hV : IsCompact ((⨆ i, isoLocus (x i) : X.left.Opens) : Set X.left) :=
    TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover (fun p : T ↦ (p.1.1.1 : Set X.left))
    (fun p ↦ p.1.1.1.isOpen) fun z hz ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz
      obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hle⟩ :=
        X.left.isBasis_affineOpens.exists_subset_of_mem_open hi (isoLocus (x i)).isOpen
      exact Set.mem_iUnion.2 ⟨⟨(⟨U, hU⟩, i), hle⟩, hzU⟩
  choose P hP₀ hP using fun p : T ↦ exists_polynomial_of_chart hL x p.1.1 p.2
  refine ⟨∏ p ∈ t, P p, Finset.prod_ne_zero_iff.2 fun p _ ↦ hP₀ p, fun c hc z ⟨i, hz⟩ ↦ ?_⟩
  obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 (ht (Opens.mem_iSup.2 ⟨i, hz⟩))
  have h := hP p c fun h ↦ hc (by rw [map_prod]; exact Finset.prod_eq_zero hp h)
  exact ⟨⟨_, hzp, h.1⟩, h.2 z hzp⟩

-- The case of all sections in a finite-dimensional space `W`, in the coordinates of a basis.
private theorem exists_polynomial_submodule [QuasiCompact X.hom] (hL : IsLineBundle L)
    (W : Submodule k (𝟙_ X.left.Modules ⟶ L)) {ι : Type*} [Finite ι] (b : Module.Basis ι k W) :
    ∃ P : MvPolynomial ι k, (∃ s : W, MvPolynomial.eval (b.repr s) P ≠ 0) ∧
      ∀ s : W, MvPolynomial.eval (b.repr s) P ≠ 0 → ∀ z : zeroScheme s.1,
        (∃ t ∈ W, (zeroSchemeIdeal s.1).subschemeι z ∉ (zeroSchemeIdeal t).support) →
        (∃ V : (zeroScheme s.1).Opens, z ∈ V ∧
          Smooth (V.ι ≫ (zeroSchemeIdeal s.1).subschemeι ≫ X.hom)) ∧
        ringKrullDim ((zeroScheme s.1).presheaf.stalk z) + 1 =
          ringKrullDim (X.left.presheaf.stalk ((zeroSchemeIdeal s.1).subschemeι z)) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hsum (s : W) : (∑ i, b.repr s i • (b i : 𝟙_ X.left.Modules ⟶ L)) = s.1 := by
    have h := congrArg W.subtype (b.sum_repr s)
    rw [map_sum] at h
    exact h
  obtain ⟨P, hP₀, hP⟩ := exists_polynomial hL fun i ↦ (b i : 𝟙_ X.left.Modules ⟶ L)
  refine ⟨P, ?_, fun s hs z ⟨t, ht, hz⟩ ↦ ?_⟩
  · by_contra! h
    refine hP₀ (MvPolynomial.funext fun c ↦ ?_)
    have h₁ := h (b.equivFun.symm c)
    rw [map_zero, ← h₁]
    exact congrArg (fun c ↦ MvPolynomial.eval c P) (b.equivFun.apply_symm_apply c).symm
  · have h := hP _ hs
    rw [hsum] at h
    refine h z (exists_mem_isoLocus_of_sum (c := b.repr ⟨t, ht⟩) hL ?_)
    rw [hsum]
    by_contra h₁
    exact hz ((support_zeroSchemeIdeal hL t).ge h₁)

/-- **Bertini's theorem with base points, in characteristic zero.** Let `X` be a smooth and
quasi-compact scheme over a field `k` of characteristic zero, `L` a line bundle on `X`, and `W` a
finite-dimensional vector space of global sections of `L`, with a basis `b`. Then there is a
polynomial `P` over `k` in the coordinates with respect to `b` such that

* `P` does not vanish at some section in `W`, so that the sections at which it does not vanish form
  a nonempty Zariski open subset of `W`;
* for every section `s` in this subset, the zero scheme of `s` is smooth over `k` at each of its
  points `z` which is not a common zero of the sections in `W`: some open neighbourhood `V` of `z`
  in the zero scheme is smooth over `k`.

Related work: [S. L. Kleiman, *Bertini and his two fundamental theorems* (Theorem (4.1),
p. 16)][kleiman1997bertini] (not read; unverified). -/
theorem exists_forall_smooth_zeroScheme_of_notMem_baseLocus [QuasiCompact X.hom]
    (hL : IsLineBundle L) (W : Submodule k (𝟙_ X.left.Modules ⟶ L)) {ι : Type*} [Finite ι]
    (b : Module.Basis ι k W) :
    ∃ P : MvPolynomial ι k, (∃ s : W, MvPolynomial.eval (b.repr s) P ≠ 0) ∧
      ∀ s : W, MvPolynomial.eval (b.repr s) P ≠ 0 → ∀ z : zeroScheme s.1,
        (∃ t ∈ W, (zeroSchemeIdeal s.1).subschemeι z ∉ (zeroSchemeIdeal t).support) →
        ∃ V : (zeroScheme s.1).Opens, z ∈ V ∧
          Smooth (V.ι ≫ (zeroSchemeIdeal s.1).subschemeι ≫ X.hom) := by
  obtain ⟨P, hP₀, hP⟩ := exists_polynomial_submodule hL W b
  exact ⟨P, hP₀, fun s hs z hz ↦ (hP s hs z hz).1⟩

/-- **Bertini's theorem with base points.** Let `X` be a smooth variety over the complex numbers,
`L` a line bundle on `X`, and `W` a finite-dimensional vector space of global sections of `L`.
Assume that no prime divisor of `X` lies in the zero scheme of every nonzero section in `W`: the
linear system of these zero schemes has no fixed component. The prime divisors are given by the
points `z` of codimension one. The base locus is the set of the common zeros of the sections in `W`.
Then there is a nonempty Zariski open subset `U` of `W` such that for every section `s` in `U` the
zero scheme of `s` is smooth over the complex numbers at each of its points `z` outside of the base
locus: some open neighbourhood `V` of `z` in the zero scheme is smooth.

The subset `U` is the set of the sections at which a polynomial in the coordinates with respect to a
basis of `W` does not vanish. A variety is separated, of finite type and geometrically reduced; it
can be reducible. This is a case of `exists_forall_smooth_zeroScheme_of_notMem_baseLocus`, and the
assumption on the prime divisors is not used.

Source: [S. L. Kleiman, *Bertini and his two fundamental theorems* (Theorem (4.1),
p. 16)][kleiman1997bertini] (not read; unverified). -/
theorem exists_forall_smooth_zeroScheme_of_notMem_baseLocus_complex {X : Over (Spec (.of ℂ))}
    [IsVariety ℂ X.left] [Smooth X.hom] {L : X.left.Modules} (hL : IsLineBundle L)
    (W : Submodule ℂ (𝟙_ X.left.Modules ⟶ L)) [FiniteDimensional ℂ W]
    (_ : ∀ z : X.left, Order.coheight z = 1 →
      ¬ ∀ s ∈ W, s ≠ 0 → z ∈ (zeroSchemeIdeal s).support) :
    ∃ U : Set W, U.Nonempty ∧
      (∃ P : MvPolynomial (Fin (Module.finrank ℂ W)) ℂ,
        U = {s | MvPolynomial.eval ((Module.finBasis ℂ W).repr s) P ≠ 0}) ∧
      ∀ s ∈ U, ∀ z : zeroScheme s.1,
        (zeroSchemeIdeal s.1).subschemeι z ∉ {x | ∀ t ∈ W, x ∈ (zeroSchemeIdeal t).support} →
        ∃ V : (zeroScheme s.1).Opens, z ∈ V ∧
          Smooth (V.ι ≫ (zeroSchemeIdeal s.1).subschemeι ≫ X.hom) := by
  have : QuasiCompact X.hom := IsVariety.quasiCompact (k := ℂ) (X := X.left)
  obtain ⟨P, hP₀, hP⟩ := exists_forall_smooth_zeroScheme_of_notMem_baseLocus hL W
    (Module.finBasis ℂ W)
  refine ⟨{s | MvPolynomial.eval ((Module.finBasis ℂ W).repr s) P ≠ 0}, hP₀, ⟨P, rfl⟩,
    fun s hs z hz ↦ hP s hs z ?_⟩
  by_contra! h
  exact hz h

set_option backward.isDefEq.respectTransparency.types false in
/-- **Bertini's theorem without base points, in characteristic zero.** Let `X` be a smooth and
quasi-compact scheme over a field `k` of characteristic zero, `L` a line bundle on `X`, and `W` a
finite-dimensional vector space of global sections of `L`, with a basis `b`. Assume that the
sections in `W` have no common zero. Then there is a polynomial `P` over `k` in the coordinates with
respect to `b` such that

* `P` does not vanish at some section in `W`, so that the sections at which it does not vanish form
  a nonempty Zariski open subset of `W`;
* for every section `s` in this subset, the zero scheme of `s` is smooth over `k`, and it has
  codimension one in `X` at each of its points `z`: the dimension of its local ring at `z` is one
  less than the dimension of the local ring of `X`.

The zero scheme can be empty, and it can be disconnected. -/
theorem exists_forall_smooth_zeroScheme [QuasiCompact X.hom] (hL : IsLineBundle L)
    (W : Submodule k (𝟙_ X.left.Modules ⟶ L)) {ι : Type*} [Finite ι] (b : Module.Basis ι k W)
    (hW : ∀ z : X.left, ∃ t ∈ W, z ∉ (zeroSchemeIdeal t).support) :
    ∃ P : MvPolynomial ι k, (∃ s : W, MvPolynomial.eval (b.repr s) P ≠ 0) ∧
      ∀ s : W, MvPolynomial.eval (b.repr s) P ≠ 0 →
        Smooth ((zeroSchemeIdeal s.1).subschemeι ≫ X.hom) ∧
        ∀ z : zeroScheme s.1, ringKrullDim ((zeroScheme s.1).presheaf.stalk z) + 1 =
          ringKrullDim (X.left.presheaf.stalk ((zeroSchemeIdeal s.1).subschemeι z)) := by
  obtain ⟨P, hP₀, hP⟩ := exists_polynomial_submodule hL W b
  refine ⟨P, hP₀, fun s hs ↦ ⟨?_, fun z ↦ (hP s hs z (hW _)).2⟩⟩
  choose V hzV hV using fun z ↦ (hP s hs z (hW _)).1
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) V
    (top_le_iff.1 fun z _ ↦ Opens.mem_iSup.2 ⟨z, hzV z⟩)).2 hV

end AlgebraicGeometry.Scheme.Modules

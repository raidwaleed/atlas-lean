/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.TwoAffineCech
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCharts
public import MathlibExt.AlgebraicGeometry.NumericalCurveCones
public import MathlibExt.AlgebraicGeometry.PolynomialBranchPoints
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace
public import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.Dimension
public import MathlibExt.AlgebraicGeometry.ProjSpace.Basic
import MathlibExt.AlgebraicGeometry.ValuativeExtension

/-!
# Projective line

The projective line as a curve: its two charts, its cohomology and its genus. This file belongs to
chapter 9 of the proof of the cone theorem, which is told in
`MoriCone/PolynomialMaps/RationalCurves.lean`.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialMaps

open LineBundleSections ProjectiveCharts

/-! ### The two standard charts of the projective line -/

section

open HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k

/-- The restriction from the chart `D₊(X₀)` to `D₊(X₀ X₁)`. -/
private abbrev map₀ : Away 𝒜 (X 0) →+* Away 𝒜 (X 0 * X 1) :=
  awayMap 𝒜 (ProjSpace.X_mem_one k 1 1) rfl

/-- The restriction from the chart `D₊(X₁)` to `D₊(X₀ X₁)`. -/
private abbrev map₁ : Away 𝒜 (X 1) →+* Away 𝒜 (X 0 * X 1) :=
  awayMap 𝒜 (ProjSpace.X_mem_one k 1 0) (mul_comm _ _)

private theorem X_mul_mem : (X 0 * X 1 : MvPolynomial (Fin (1 + 1)) k) ∈ 𝒜 (1 + 1) :=
  SetLike.mul_mem_graded (ProjSpace.X_mem_one k 1 0) (ProjSpace.X_mem_one k 1 1)

private theorem monomial_mem_sup_range (m : ℕ) (e : Fin (1 + 1) →₀ ℕ) (he : e 0 + e 1 = m * (1 + 1))
    (c : k) (hm : monomial e c ∈ 𝒜 (m • (1 + 1))) :
    Away.mk 𝒜 (X_mul_mem k) m (monomial e c) hm ∈
      (map₀ k).range.toAddSubgroup ⊔ (map₁ k).range.toAddSubgroup := by
  rcases le_or_gt m (e 1) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have hm0 : C c * X 1 ^ j ∈ 𝒜 (j • 1) := by
      rw [smul_eq_mul, mul_one]
      have := (isHomogeneous_C (Fin (1 + 1)) c).mul (isHomogeneous_X_pow (1 : Fin (1 + 1)) j)
      rw [zero_add] at this
      exact (mem_homogeneousSubmodule _ _).mpr this
    refine AddSubgroup.mem_sup_left ⟨Away.mk 𝒜 (ProjSpace.X_mem_one k 1 0) j _ hm0, ?_⟩
    rw [awayMap_mk]
    apply val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [show monomial e c = C c * X 0 ^ e 0 * X 1 ^ e 1 from monomial_fin_two e c]
    have h0 : e 0 + j = m := by omega
    rw [hj, ← h0]
    ring
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h
    have hm1 : C c * X 0 ^ (j + 1) ∈ 𝒜 ((j + 1) • 1) := by
      rw [smul_eq_mul, mul_one]
      have := (isHomogeneous_C (Fin (1 + 1)) c).mul
        (isHomogeneous_X_pow (0 : Fin (1 + 1)) (j + 1))
      rw [zero_add] at this
      exact (mem_homogeneousSubmodule _ _).mpr this
    refine AddSubgroup.mem_sup_right ⟨Away.mk 𝒜 (ProjSpace.X_mem_one k 1 1) (j + 1) _ hm1, ?_⟩
    rw [awayMap_mk]
    apply val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [show monomial e c = C c * X 0 ^ e 0 * X 1 ^ e 1 from monomial_fin_two e c]
    have h0 : e 0 = m + (j + 1) := by omega
    rw [h0, hj]
    ring

private theorem away_mk_eq_sum {f : MvPolynomial (Fin (1 + 1)) k} {d : ℕ} (hf : f ∈ 𝒜 d) (m : ℕ)
    (a : MvPolynomial (Fin (1 + 1)) k) (ha : a ∈ 𝒜 (m • d))
    (hmem : ∀ e ∈ a.support, monomial e (a.coeff e) ∈ 𝒜 (m • d)) :
    Away.mk 𝒜 hf m a ha = ∑ e ∈ a.support.attach, Away.mk 𝒜 hf m _ (hmem e.1 e.2) := by
  apply val_injective
  have hval : (val : Away 𝒜 f → Localization.Away f) =
      (algebraMap (Away 𝒜 f) (Localization.Away f)) := rfl
  rw [hval, map_sum]
  simp only [← hval, Away.val_mk]
  rw [Finset.sum_attach a.support
    (fun e ↦ Localization.mk (monomial e (a.coeff e))
      (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f)), ← Localization.mk_sum]
  congr 1
  exact MvPolynomial.as_sum a

private theorem mem_sup_range (s : Away 𝒜 (X 0 * X 1)) :
    s ∈ (map₀ k).range.toAddSubgroup ⊔ (map₁ k).range.toAddSubgroup := by
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (X_mul_mem k) s
  have ha' : a.IsHomogeneous (m • (1 + 1)) := (mem_homogeneousSubmodule _ a).mp ha
  have hdeg : ∀ e ∈ a.support, (e : Fin (1 + 1) →₀ ℕ).degree = m • (1 + 1) := fun e he ↦ by
    rw [Finsupp.degree_eq_weight_one]; exact ha' (MvPolynomial.mem_support_iff.mp he)
  rw [away_mk_eq_sum k (X_mul_mem k) m a ha fun e he ↦
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (hdeg e he))]
  refine AddSubgroup.sum_mem _ fun e _ ↦ monomial_mem_sup_range k m e.1 ?_ _ _
  have := hdeg e.1 e.2
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, smul_eq_mul] at this
  exact this

/-- Every fraction over `X₀ X₁` is the restriction from `D₊(X₀)` minus the restriction from
`D₊(X₁)`. -/
private theorem exists_eq_sub (s : Away 𝒜 (X 0 * X 1)) :
    ∃ (a : Away 𝒜 (X 0)) (b : Away 𝒜 (X 1)), s = map₀ k a - map₁ k b := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := AddSubgroup.mem_sup.mp (mem_sup_range k s)
  exact ⟨a, -b, by rw [map_neg, sub_neg_eq_add, h]⟩

/-- Every regular function on `D₊(X₀) ∩ D₊(X₁)` is the restriction of one on `D₊(X₀)` minus the
restriction of one on `D₊(X₁)`. -/
private theorem exists_resR_sub (r : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (X 0) ⊓ Proj.basicOpen 𝒜 (X 1))) :
    ∃ (a : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (X 0))) (b : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (X 1))),
      r = resR inf_le_left a - resR inf_le_right b := by
  have hV : Proj.basicOpen 𝒜 (X 0 * X 1) = Proj.basicOpen 𝒜 (X 0) ⊓ Proj.basicOpen 𝒜 (X 1) :=
    Proj.basicOpen_mul 𝒜 _ _
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway 𝒜 (X 0 * X 1) (X_mul_mem k) (by norm_num)).hom).2 (resR hV.le r)
  rw [Proj.basicOpenIsoAway_hom] at hs
  obtain ⟨a, b, rfl⟩ := exists_eq_sub k s
  refine ⟨Proj.awayToSection 𝒜 (X 0) a, Proj.awayToSection 𝒜 (X 1) b, ?_⟩
  have ha := restrict_away 𝒜 (ProjSpace.X_mem_one k 1 1) rfl a
  have hb := restrict_away 𝒜 (ProjSpace.X_mem_one k 1 0) (mul_comm _ _) b
  have h := congrArg (resR hV.ge) ((map_sub _ _ _).symm.trans hs)
  rw [show (Proj.awayToSection 𝒜 (X 0 * X 1)) (map₀ k a) = _ from ha,
    show (Proj.awayToSection 𝒜 (X 0 * X 1)) (map₁ k b) = _ from hb, resR_resR,
    show resR hV.ge (_ - _) = resR hV.ge _ - resR hV.ge _ from map_sub _ _ _, resR_resR, resR_resR,
    resR_refl] at h
  exact h.symm

/- The two standard coordinate opens cover the projective line over a field. -/
theorem basicOpen_sup_basicOpen :
    Proj.basicOpen 𝒜 (X 0) ⊔ Proj.basicOpen 𝒜 (X 1) = ⊤ := by
  rw [eq_top_iff, ← Proj.iSup_basicOpen_eq_top 𝒜 (fun i : Fin (1 + 1) ↦ X i)
    (ProjSpace.irrelevant_le_span_X k 1)]
  exact iSup_le (Fin.forall_fin_two.mpr ⟨le_sup_left, le_sup_right⟩)

open MathlibExt.AlgebraicGeometry.ProjectiveSpace CurveCohomologyCalculus.Internal in
/-- The first cohomology of the structure sheaf of the projective line over a field vanishes. -/
theorem _root_.MathlibExt.AlgebraicGeometry.isZero_cohomology_one_projectiveLine :
    Limits.IsZero (cohomology (projectiveSpace k 1).hom
      (structureModule (projectiveSpace k 1).left) 1) := by
  obtain ⟨e⟩ := nonempty_cohomology_one_equiv_cech (projectiveSpace k 1).hom (structureModule _)
    (isQC_of_isLineBundle (isLineBundle_structureModule _)).isQuasicoherent
    (Proj.isAffineOpen_basicOpen 𝒜 (X 0) (ProjSpace.X_mem_one k 1 0) one_pos)
    (Proj.isAffineOpen_basicOpen 𝒜 (X 1) (ProjSpace.X_mem_one k 1 1) one_pos)
    (basicOpen_sup_basicOpen k)
  have hsurj : Function.Surjective (cechMap (projectiveSpace k 1).hom (structureModule _)
      (Proj.basicOpen 𝒜 (X 0)) (Proj.basicOpen 𝒜 (X 1))) := fun r ↦ by
    obtain ⟨a, b, h⟩ := exists_resR_sub k r
    exact ⟨(a, b), (cechMap_apply _ _ _ _ _ _).trans h.symm⟩
  have := Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
  exact ModuleCat.isZero_iff_subsingleton.mpr e.injective.subsingleton

open ProjectiveSpace

/- The structure morphism of the projective line over `k` agrees with the standard projection
to `Spec k`. -/
theorem hom_eq_π : (projectiveSpace k 1).hom = ProjSpace.π k 1 := by
  change projToSpec 𝒜 = _
  rw [projToSpec, ProjSpace.π]
  congr 3

/-- The projective line over a field is proper over that field. -/
instance _root_.MathlibExt.AlgebraicGeometry.isProper_projectiveLine :
    IsProper (projectiveSpace k 1).hom := by
  rw [hom_eq_π]
  exact ProjSpace.isProper_π k 1

/-- The projective line over a field is integral. -/
instance _root_.MathlibExt.AlgebraicGeometry.isIntegral_projectiveLine :
    IsIntegral (projectiveSpace k 1).left :=
  WantedExt.AlgebraicGeometry.PolynomialBranchPoints.isIntegral_projectiveLine k

/- The degree-zero localization at `X₀` in the two-variable polynomial ring over a field is a
domain. -/
instance instIsDomainAwayXZero : IsDomain (Away 𝒜 (X 0)) :=
  haveI : IsDomain (Localization.Away (X 0 : MvPolynomial (Fin (1 + 1)) k)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero _))
  Function.Injective.isDomain (algebraMap (Away 𝒜 (X 0)) (Localization.Away (X 0)))
    (val_injective _)

/- The coordinate `X₁ / X₀` is not a unit in the ring of the first standard chart of the
projective line. -/
theorem ratio_not_isUnit : ¬ IsUnit (ProjSpace.ratio k 1 0 1) := by
  rintro ⟨u, hu⟩
  obtain ⟨n, a, ha, hua⟩ := Away.mk_surjective 𝒜 (ProjSpace.X_mem_one k 1 0) (↑u⁻¹)
  have h : (↑u⁻¹ : Away 𝒜 (X 0)) * ProjSpace.ratio k 1 0 1 = 1 := by rw [← hu]; exact u.inv_mul
  have h' := congrArg val h
  rw [val_mul, ← hua, Away.val_mk, ProjSpace.ratio, Away.val_mk, val_one, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h'
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h'
  have := congrArg (MvPolynomial.eval ![1, 0]) hc
  simp at this

/- The coordinate `X₁ / X₀` is nonzero in the ring of the first standard chart of the
projective line. -/
theorem ratio_ne_zero : ProjSpace.ratio k 1 0 1 ≠ 0 := by
  intro h
  have h' := congrArg val h
  rw [ProjSpace.ratio, Away.val_mk, val_zero, ← Localization.mk_zero (1 : Submonoid.powers _),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h'
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h'
  have := congrArg (MvPolynomial.eval ![1, 1]) hc
  simp at this

private theorem one_le_topologicalKrullDim :
    1 ≤ topologicalKrullDim (projectiveSpace k 1).left := by
  obtain ⟨q, hq, ht⟩ := Ideal.exists_le_maximal (Ideal.span {ProjSpace.ratio k 1 0 1})
    (fun h ↦ ratio_not_isUnit k (Ideal.span_singleton_eq_top.mp h))
  have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Away 𝒜 (X 0))) < ⟨q, hq.isPrime⟩ := by
    refine lt_of_le_of_ne (show (⊥ : Ideal _) ≤ q from bot_le) fun h ↦ ratio_ne_zero k ?_
    have h1 : ProjSpace.ratio k 1 0 1 ∈ q := ht (Ideal.mem_span_singleton_self _)
    have hq' : (⊥ : Ideal (Away 𝒜 (X 0))) = q := congrArg PrimeSpectrum.asIdeal h
    rw [← hq'] at h1
    exact (Ideal.mem_bot).mp h1
  have h1 : 1 ≤ ringKrullDim (Away 𝒜 (X 0)) := Order.one_le_krullDim_iff.mpr ⟨_, _, hlt⟩
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h1
  exact h1.trans (Topology.IsInducing.topologicalKrullDim_le
    (Proj.awayι 𝒜 (X 0) (ProjSpace.X_mem_one k 1 0) one_pos).isOpenEmbedding.isInducing)

private theorem topologicalKrullDim_le_one :
    topologicalKrullDim (projectiveSpace k 1).left ≤ 1 := by
  have h := Proj.topologicalKrullDim_lt 𝒜 (n := 2) (by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field k]
    norm_num)
  change topologicalKrullDim (Proj 𝒜) ≤ 1
  revert h
  generalize topologicalKrullDim (Proj 𝒜) = x
  intro h
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe n =>
      have h1 : ((n : ℕ∞) : WithBot ℕ∞) < ((2 : ℕ) : ℕ∞) := h
      have h2 : n < 2 := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp h1)
      have h3 : ((n : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ) : ℕ∞) :=
        WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
      exact h3

/-- The projective line over a field is a proper curve of dimension one. -/
instance _root_.MathlibExt.AlgebraicGeometry.isProperCurve_projectiveLine :
    IsProperCurve (projectiveSpace k 1).hom where
  topologicalKrullDim_eq_one :=
    le_antisymm (topologicalKrullDim_le_one k) (one_le_topologicalKrullDim k)

/-- The projective line over an algebraically closed field has genus zero. -/
theorem _root_.MathlibExt.AlgebraicGeometry.genus_projectiveLine [IsAlgClosed k] :
    genus (projectiveSpace k 1).hom = 0 :=
  have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_one_projectiveLine k)
  Module.finrank_zero_of_subsingleton

private theorem valuationRing_stalk (x : (projectiveSpace k 1).left) :
    ValuationRing ((projectiveSpace k 1).left.presheaf.stalk x) := by
  have :=
    WantedExt.AlgebraicGeometry.PolynomialBranchPoints.isPrincipalIdealRing_stalk_projectiveLine k x
  infer_instance

/- A morphism over `k` from a nonempty open subscheme of `ℙ¹` to a proper `k`-scheme extends
to `ℙ¹`. -/
theorem exists_extend {X : Over (Spec (.of k))} [IsProper X.hom] {A : Scheme.{u}}
    (j : A ⟶ (projectiveSpace k 1).left) [IsOpenImmersion j] [Nonempty A] (a : A ⟶ X.left)
    (ha : a ≫ X.hom = j ≫ (projectiveSpace k 1).hom) :
    ∃ f : projectiveSpace k 1 ⟶ X, j ≫ f.left = a := by
  obtain ⟨f, ⟨hf, hj⟩, -⟩ := IsProper.existsUnique_extension_of_valuationRing_stalk
    (projectiveSpace k 1).hom X.hom (valuationRing_stalk k) j a ha
  exact ⟨Over.homMk f hf, hj⟩

open NumericalCurveCones in
/- A morphism from the projective line over a field, viewed as a curve on its target. -/
def lineCurve {X : Over (Spec (.of k))} (f : projectiveSpace k 1 ⟶ X) : Curve X :=
  ⟨projectiveSpace k 1, f⟩

open NumericalCurveCones in
/- Over an algebraically closed field the source of the curve associated to a morphism from the
projective line has genus zero. -/
theorem genus_lineCurve [IsAlgClosed k] {X : Over (Spec (.of k))} (f : projectiveSpace k 1 ⟶ X) :
    genus (lineCurve k f).source.hom = 0 :=
  genus_projectiveLine k

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialMaps

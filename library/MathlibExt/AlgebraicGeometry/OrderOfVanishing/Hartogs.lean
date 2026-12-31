/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.LocalizationLocalization
import MathlibExt.RingTheory.IntegrallyClosed.HeightOneIntersection

/-!
# Rational functions without poles on a normal scheme

Let `X` be an integral scheme and `φ` a rational function on `X`.

* `Scheme.exists_germToFunctionField_eq_iff_forall_stalk`: `φ` is a section over a nonempty open
  subset if and only if it lies in the local rings of all its points.

Now let `X` be locally Noetherian, and `ord φ z` the order of `φ` at a point `z` of codimension one.
By convention `ord φ z = 0` at all other points, and the zero function has order zero everywhere, so
that it has no poles. Normality is only assumed at the points where it is used, as the condition
that the local ring is integrally closed.

* `Scheme.isDiscreteValuationRing_stalk_of_coheight_eq_one`: the local ring at a normal point of
  codimension one is a discrete valuation ring.
* `Scheme.exists_algebraMap_eq_iff_forall_ord_nonneg`: `φ` lies in the local ring of a normal point
  `x` if and only if it has no pole at the points of codimension one which specialize to `x`.
* `Scheme.exists_germToFunctionField_eq_iff_forall_ord_nonneg`: if `X` is normal at the points of a
  nonempty open subset `U`, then `φ` is a section over `U` if and only if it has no pole of
  codimension one in `U`. This is the algebraic form of Hartogs' theorem.
* `Scheme.bijective_map_of_forall_coheight_eq_one_mem`: so sections over `U` are the same as
  sections over a nonempty open subset of `U` which contains all points of codimension one of `U`.
* `Scheme.exists_isUnit_algebraMap_eq_of_forall_ord_eq_zero`,
  `Scheme.exists_isUnit_germToFunctionField_eq_of_forall_ord_eq_zero`: let `X` be normal at `x`,
  respectively at the points of `U`. A nonzero rational function of order zero at the points of
  codimension one which specialize to `x`, respectively at the points of codimension one of `U`, is
  a unit of the local ring at `x`, respectively an invertible section over `U`.
* `Scheme.finite_setOf_ord_ne_zero`: on a Noetherian scheme, normal or not, `ord φ z` is nonzero at
  only finitely many points `z`, for the convention above.

A Noetherian normal domain is the intersection of its localizations at the prime ideals of height
one. This is applied to the local rings of `X`, whose prime ideals correspond to the points which
specialize to the given one.

## Special cases and related results

* For a smooth proper integral curve over a field: `CurvePrincipalParts.pointDVR`, the discrete
  valuation rings, and `CurvePrincipalParts.finite_orders`, the finiteness.
* For normal varieties over a field: `LogPairDiscrepancyWanted.local_unit_of_ord_eq_zero`, the units
  of the local rings, and the private lemmas `prime_dvr` (the discrete valuation rings),
  `affine_lift` (functions of order zero on an affine open subset) and `finite_orders`.

Other local rings which are discrete valuation rings, on schemes which need not be integral, are
those at the generic points of

* the fibres of a smooth scheme over the nonzero primes of a Dedekind domain
  (`isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber`);
* the special fibre of a smooth scheme over a discrete valuation ring
  (`isDiscreteValuationRing_stalk_of_smooth_of_generic_specialFiber`);
* the special fibre of a model over a discrete valuation ring whose local rings are normal domains
  (`DivisorialModels.vertical_dvr`).

## References

* [The Stacks project authors, *The Stacks Project* (Tag 031T, Lemma 10.157.6, second
  item)][stacks-project], for the intersection of the localizations of a Noetherian normal domain.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-! ### Rational functions and local rings -/

private theorem germToFunctionField_map {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U)
    (s : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map i.op s) = X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

-- If `z` specializes to `x`, the local ring at `x` maps to the function field through the local
-- ring at `z`.
private theorem algebraMap_stalkSpecializes {z x : X} (h : z ⤳ x) (a : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf (genericPoint_specializes z) h a

variable {φ : X.functionField}

/-- Let `X` be an integral scheme and `U` a nonempty open subset. A rational function is a section
over `U` if and only if it lies in the local ring of every point of `U`. -/
theorem exists_germToFunctionField_eq_iff_forall_stalk {U : X.Opens} [Nonempty U] :
    (∃ s : Γ(X, U), X.germToFunctionField U s = φ) ↔
      ∀ x ∈ U, ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = φ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s, rfl⟩ x hx
    exact ⟨_, X.algebraMap_germ_eq_germToFunctionField hx s⟩
  have key (x : U) : ∃ (W : X.Opens) (_ : W ≤ U) (_ : x.1 ∈ W) (s : Γ(X, W)),
      ∀ [Nonempty W], X.germToFunctionField W s = φ := by
    obtain ⟨a, ha⟩ := h x.1 x.2
    obtain ⟨W, hW, s, rfl⟩ := X.presheaf.exists_germ_eq a
    refine ⟨W ⊓ U, inf_le_right, ⟨hW, x.2⟩, X.presheaf.map (homOfLE inf_le_left).op s, ?_⟩
    intro _
    have : Nonempty W := ⟨⟨x, hW⟩⟩
    rw [germToFunctionField_map, ← ha]
    exact (X.algebraMap_germ_eq_germToFunctionField hW s).symm
  choose W hWU hxW s hs using key
  have hne (x) : Nonempty (W x) := ⟨⟨x.1, hxW x⟩⟩
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' W U (fun x ↦ homOfLE (hWU x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW _⟩) s fun x y ↦ by
      obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (W x).isOpen (W y).isOpen ⟨x, hxW x⟩
        ⟨y, hxW y⟩
      have : Nonempty ↥(W x ⊓ W y).toScheme := ⟨⟨z, hz⟩⟩
      have := hne x
      have := hne y
      apply X.germToFunctionField_injective (W x ⊓ W y)
      change X.germToFunctionField _ (X.presheaf.map _ (s x)) =
        X.germToFunctionField _ (X.presheaf.map _ (s y))
      rw [germToFunctionField_map, germToFunctionField_map, hs, hs]
  obtain ⟨x⟩ := ‹Nonempty U›
  have := hne x
  refine ⟨t, ?_⟩
  rw [← hs x, ← ht x]
  exact (germToFunctionField_map _ t).symm

/-! ### Points of codimension one -/

variable [IsLocallyNoetherian X]

/-- The local ring of an integral locally Noetherian scheme at a point of codimension one is a
discrete valuation ring if it is integrally closed.

This generalizes `MathlibExt.AlgebraicGeometry.CurvePrincipalParts.pointDVR`, for a point other than
the generic point on a smooth proper integral curve over a field: such a point has codimension one,
and its local ring is regular, hence integrally closed. -/
theorem isDiscreteValuationRing_stalk_of_coheight_eq_one {z : X}
    [IsIntegrallyClosed (X.presheaf.stalk z)] (hz : coheight z = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have : Ring.DimensionLEOne (X.presheaf.stalk z) := ⟨fun hP₀ hP ↦ hP.isMaximal_of_ne_bot hP₀⟩
  have hdim : ringKrullDim (X.presheaf.stalk z) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hz]
    rfl
  have hfield : ¬ IsField (X.presheaf.stalk z) := fun h ↦ by
    rw [ringKrullDim_eq_zero_of_isField h] at hdim
    exact zero_ne_one hdim
  have : IsDedekindDomain (X.presheaf.stalk z) := {}
  exact ((IsDiscreteValuationRing.TFAE _ hfield).out 1 3).mpr this

omit [IsLocallyNoetherian X] in
-- A prime ideal `P` of the local ring at `x` is given by a point `z` which specializes to `x`. The
-- local ring at `z` is the localization at `P`, inside the function field.
private theorem exists_specializes {V : X.Opens} (hV : IsAffineOpen V) (x : V)
    (P : Ideal (X.presheaf.stalk (x : X))) [hP : P.IsPrime] :
    ∃ z : X, z ⤳ x ∧ (coheight z : WithBot ℕ∞) = P.height ∧
      (IsIntegrallyClosed (X.presheaf.stalk (x : X)) → IsIntegrallyClosed (X.presheaf.stalk z)) ∧
      ∀ a : X.presheaf.stalk z, ∃ s ∉ P, ∃ b : X.presheaf.stalk (x : X),
        algebraMap _ X.functionField s * algebraMap _ X.functionField a =
          algebraMap _ X.functionField b := by
  have : Nonempty V := ⟨x⟩
  let p : Ideal Γ(X, V) := (hV.primeIdealOf x).asIdeal
  have hx : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p := hV.isLocalization_stalk x
  let Q : Ideal Γ(X, V) := P.comap (algebraMap Γ(X, V) (X.presheaf.stalk (x : X)))
  let y : V := hV.isoSpec.inv ⟨Q, inferInstance⟩
  have hy : hV.primeIdealOf y = ⟨Q, inferInstance⟩ :=
    (Scheme.homeoOfIso hV.isoSpec).apply_symm_apply _
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (y : X)) Q := by
    have := hV.isLocalization_stalk y
    rwa [hy] at this
  refine ⟨y, ?_, ?_, fun hn ↦ ?_, fun a ↦ ?_⟩
  · have hle : Q ≤ p := fun a ha ↦
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (x : X)) p a).1
        (IsLocalRing.le_maximalIdeal hP.ne_top ha)
    have h := ((PrimeSpectrum.le_iff_specializes (hV.primeIdealOf y) (hV.primeIdealOf x)).1
      (by rw [hy]; exact hle)).map hV.fromSpec.continuous
    rwa [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf] at h
  · rw [← ringKrullDim_stalk_eq_coheight,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q (X.presheaf.stalk (y : X))]
    exact congrArg _ (IsLocalization.height_under p.primeCompl P)
  · have : IsLocalization.AtPrime (Localization.AtPrime P) Q :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization p.primeCompl
        (Localization.AtPrime P) P
    have : IsIntegrallyClosed (Localization.AtPrime P) :=
      isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors
    exact .of_equiv (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime P)
      (X.presheaf.stalk (y : X))).toRingEquiv
  · obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl a
    refine ⟨algebraMap Γ(X, V) _ s, s.2, algebraMap Γ(X, V) _ b, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk (y : X)) X.functionField,
      IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk (y : X)) X.functionField b,
      ← map_mul, IsLocalization.mk'_spec']

/-! ### Functions without poles -/

/-- **Algebraic Hartogs at a point.** Let `X` be an integral locally Noetherian scheme and `x` a
point at which the local ring is integrally closed. A rational function lies in the local ring at
`x` if and only if its order is nonnegative at every point of codimension one which specializes to
`x`. This includes the zero function, whose order is zero by convention.

Source: [The Stacks project authors, *The Stacks Project* (Tag 031T, Lemma 10.157.6, second
item)][stacks-project], for a Noetherian normal domain; formalized here for the local rings of a
scheme. -/
theorem exists_algebraMap_eq_iff_forall_ord_nonneg {x : X}
    [IsIntegrallyClosed (X.presheaf.stalk x)] :
    (∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = φ) ↔
      ∀ z : X, coheight z = 1 → z ⤳ x → 0 ≤ ord φ z := by
  constructor
  · rintro ⟨a, rfl⟩ z - hzx
    rw [← algebraMap_stalkSpecializes hzx]
    obtain h | h := eq_or_ne (X.presheaf.stalkSpecializes hzx a) 0
    · rw [h, map_zero, ord_zero]
      rfl
    · exact ord_algebraMap_nonneg h
  · intro h
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    refine IsIntegrallyClosed.exists_algebraMap_eq_of_forall_height_eq_one φ fun P hP hP₁ ↦ ?_
    obtain ⟨z, hzx, hz, hn, hs⟩ := exists_specializes hV ⟨x, hxV⟩ P
    have hz₁ : coheight z = 1 := by
      rw [hP₁] at hz
      exact_mod_cast hz
    have := hn inferInstance
    have := isDiscreteValuationRing_stalk_of_coheight_eq_one hz₁
    obtain ⟨a, rfl⟩ := (exists_algebraMap_eq_iff_ord_nonneg φ).2 (h z hz₁ hzx)
    exact hs a

/-- **Algebraic Hartogs.** Let `X` be an integral locally Noetherian scheme and `U` a nonempty open
subset at whose points the local rings are integrally closed. A rational function is a section over
`U` if and only if its order is nonnegative at every point of codimension one of `U`. This includes
the zero function, whose order is zero by convention. -/
theorem exists_germToFunctionField_eq_iff_forall_ord_nonneg {U : X.Opens} [Nonempty U]
    (hU : ∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x)) :
    (∃ s : Γ(X, U), X.germToFunctionField U s = φ) ↔ ∀ z ∈ U, coheight z = 1 → 0 ≤ ord φ z := by
  rw [exists_germToFunctionField_eq_iff_forall_stalk]
  refine ⟨fun h z hz hz₁ ↦ ?_, fun h x hx ↦ ?_⟩
  · have := hU z hz
    exact exists_algebraMap_eq_iff_forall_ord_nonneg.1 (h z hz) z hz₁ specializes_rfl
  · have := hU x hx
    exact exists_algebraMap_eq_iff_forall_ord_nonneg.2 fun z hz₁ hzx ↦
      h z (hzx.mem_open U.isOpen hx) hz₁

/-- **Extension of sections in codimension two.** Let `X` be an integral locally Noetherian scheme
and `U` an open subset at whose points the local rings are integrally closed. The restriction of
sections to a nonempty open subset of `U` which contains every point of codimension one of `U` is
bijective. -/
theorem bijective_map_of_forall_coheight_eq_one_mem {U V : X.Opens} [Nonempty V] (h : V ≤ U)
    (hU : ∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x))
    (hV : ∀ z ∈ U, coheight z = 1 → z ∈ V) :
    Function.Bijective (X.presheaf.map (homOfLE h).op) := by
  obtain ⟨y⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨y⟩
  have : Nonempty U := ⟨⟨y.1, h y.2⟩⟩
  refine ⟨fun s t hst ↦ X.germToFunctionField_injective U ?_, fun s ↦ ?_⟩
  · rw [← germToFunctionField_map (homOfLE h) s, hst, germToFunctionField_map]
  · obtain ⟨t, ht⟩ := (exists_germToFunctionField_eq_iff_forall_ord_nonneg hU).2 fun z hz hz₁ ↦
      (exists_germToFunctionField_eq_iff_forall_ord_nonneg fun x hx ↦ hU x (h hx)).1 ⟨s, rfl⟩ z
        (hV z hz hz₁) hz₁
    exact ⟨t, X.germToFunctionField_injective V ((germToFunctionField_map _ t).trans ht)⟩

/-! ### Functions without zeros or poles -/

/-- Let `X` be an integral locally Noetherian scheme and `x` a point at which the local ring is
integrally closed. A nonzero rational function whose order is zero at every point of codimension one
which specializes to `x` is a unit of the local ring at `x`.

This generalizes `WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted.local_unit_of_ord_eq_zero`,
for a normal variety over a field and a function of order zero at every point of codimension one of
a neighbourhood of `x`. -/
theorem exists_isUnit_algebraMap_eq_of_forall_ord_eq_zero {x : X}
    [IsIntegrallyClosed (X.presheaf.stalk x)] (h₀ : φ ≠ 0)
    (h : ∀ z : X, coheight z = 1 → z ⤳ x → ord φ z = 0) :
    ∃ a, IsUnit a ∧ algebraMap (X.presheaf.stalk x) X.functionField a = φ := by
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_iff_forall_ord_nonneg.2 fun z hz hzx ↦ (h z hz hzx).ge
  obtain ⟨b, hb⟩ := (exists_algebraMap_eq_iff_forall_ord_nonneg (φ := φ⁻¹)).2 fun z hz hzx ↦ by
    rw [ord_inv, h z hz hzx, neg_zero]
  refine ⟨a, IsUnit.of_mul_eq_one b (IsFractionRing.injective _ X.functionField ?_), ha⟩
  rw [map_mul, ha, hb, mul_inv_cancel₀ h₀, map_one]

/-- Let `X` be an integral locally Noetherian scheme and `U` a nonempty open subset at whose points
the local rings are integrally closed. A nonzero rational function whose order is zero at every
point of codimension one of `U` is an invertible section over `U`. -/
theorem exists_isUnit_germToFunctionField_eq_of_forall_ord_eq_zero {U : X.Opens} [Nonempty U]
    (hU : ∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x)) (h₀ : φ ≠ 0)
    (h : ∀ z ∈ U, coheight z = 1 → ord φ z = 0) :
    ∃ s : Γ(X, U), IsUnit s ∧ X.germToFunctionField U s = φ := by
  obtain ⟨a, ha⟩ := (exists_germToFunctionField_eq_iff_forall_ord_nonneg hU).2 fun z hz hz₁ ↦
    (h z hz hz₁).ge
  obtain ⟨b, hb⟩ := (exists_germToFunctionField_eq_iff_forall_ord_nonneg (φ := φ⁻¹) hU).2
    fun z hz hz₁ ↦ by rw [ord_inv, h z hz hz₁, neg_zero]
  refine ⟨a, IsUnit.of_mul_eq_one b (X.germToFunctionField_injective U ?_), ha⟩
  rw [map_mul, ha, hb, mul_inv_cancel₀ h₀, map_one]

/-- On an integral Noetherian scheme, the order `ord φ z` of a rational function `φ` is nonzero at
only finitely many points `z`. Here `ord φ z = 0` by convention if `z` is not of codimension one,
and the zero function has order zero everywhere.

This generalizes `MathlibExt.AlgebraicGeometry.CurvePrincipalParts.finite_orders`, for the points
other than the generic point on a smooth proper integral curve over a field. -/
theorem finite_setOf_ord_ne_zero [NoetherianSpace X] (φ : X.functionField) :
    {z : X | ord φ z ≠ 0}.Finite := by
  obtain rfl | h₀ := eq_or_ne φ 0
  · simp
  obtain ⟨U, -, s, hU, rfl, hs⟩ := exists_isUnit_germ_eq X φ h₀
  have hcl := U.isOpen.isClosed_compl
  have : QuasiSober (↑(U : Set X)ᶜ) := hcl.isClosedEmbedding_subtypeVal.quasiSober
  have hne : closure ((U : Set X)ᶜ) ≠ Set.univ := by
    rw [hcl.closure_eq, Set.compl_ne_univ]
    obtain ⟨p⟩ := hU
    exact ⟨p.1, p.2⟩
  refine (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hne).subset fun z hz ↦ ?_
  exact ⟨fun hzU ↦ hz (ord_of_isUnit hs hzU),
    by_contra fun h ↦ hz (ord_eq_zero_of_coheight_neq_one h _)⟩

end AlgebraicGeometry.Scheme

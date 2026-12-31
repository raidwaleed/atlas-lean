/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.GeometricFibres.Hypersurface
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Flat.Basic
import MathlibExt.RingTheory.Flat.GenericFlatness
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Specialization and localization

For a finite type domain over a Noetherian domain, a nonzero denominator remains a
non-zero-divisor on the field fibers over a dense open. This follows by making the quotient
by the denominator flat over the base, then tensoring the exact sequence for multiplication.
The fibers of a dominant finite type map are nonempty over a dense open by Chevalley.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors
open PrimeSpectrum Topology

namespace MathlibExt.GeometricFibres.Internal

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

section Nonempty

variable [IsDomain R]

/- A constructible condition is constant near the generic point of an integral affine scheme. -/
private theorem constructible_near_bot {U : Set (PrimeSpectrum R)} (h : IsConstructible U) :
    ∀ᶠ p in 𝓝 (⊥ : PrimeSpectrum R), p ∈ U ↔ (⊥ : PrimeSpectrum R) ∈ U := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases h : (⊥ : PrimeSpectrum R) ∈ U
    · filter_upwards [hU.mem_nhds h] with p hp
      exact iff_of_true hp h
    · exact Filter.Eventually.of_forall fun p ↦
        iff_of_false (fun hp ↦ h (((le_iff_specializes _ _).mp bot_le).mem_open hU hp)) h
  | union _ _ _ _ hs ht =>
    filter_upwards [hs, ht] with p hp hp'
    exact or_congr hp hp'
  | compl _ _ hs =>
    filter_upwards [hs] with p hp
    exact hp.not

omit [IsDomain R] in
private theorem nontrivial_of_mem_range (L : Type u) [Field L] [Algebra R L]
    (h : (⟨RingHom.ker (algebraMap R L), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
      Set.range (comap (algebraMap R B))) : Nontrivial (L ⊗[R] B) := by
  let I := RingHom.ker (algebraMap R L)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  let K := I.ResidueField
  let φ : K →+* L := Ideal.ResidueField.lift I (algebraMap R L) le_rfl
    (fun x hx ↦ isUnit_iff_ne_zero.mpr (show algebraMap R L x ≠ 0 from hx))
  let : Algebra K L := φ.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦
    (Ideal.ResidueField.lift_algebraMap I (algebraMap R L) le_rfl _ r).symm
  have : Nontrivial (K ⊗[R] B) := (PrimeSpectrum.nontrivial_iff_mem_rangeComap
    (S := B) ⟨I, hI⟩).mpr h
  have : Nontrivial (L ⊗[K] (K ⊗[R] B)) := inferInstance
  exact (Algebra.TensorProduct.cancelBaseChange R K K L B).injective.nontrivial

/- A dominant morphism of finite type has nonempty field fibers on a dense open. -/
private theorem nonempty_on_open [IsNoetherianRing R] [IsDomain B] [Algebra.FiniteType R B]
    (hi : Function.Injective (algebraMap R B)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
      algebraMap R L r ≠ 0 → Nontrivial (L ⊗[R] B) := by
  have hft : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  let U := Set.range (comap (algebraMap R B))
  have hU : IsConstructible U := PrimeSpectrum.isConstructible_range_comap
    (RingHom.finitePresentation_algebraMap.mpr hft)
  have hbot : (⊥ : PrimeSpectrum R) ∈ U := by
    refine ⟨⊥, PrimeSpectrum.ext ?_⟩
    rw [comap_asIdeal, asIdeal_bot, asIdeal_bot, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hi
  have hn : U ∈ 𝓝 (⊥ : PrimeSpectrum R) :=
    (constructible_near_bot hU).mono fun _ hp ↦ hp.mpr hbot
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp hn
  refine ⟨r, (by simpa [mem_basicOpen] using hr), fun L _ _ hL ↦ ?_⟩
  exact nontrivial_of_mem_range L (hsub (show (⟨RingHom.ker (algebraMap R L),
    RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈ basicOpen r from hL))

end Nonempty

section Localization

variable (R) (L : Type u) [Field L] [Algebra R L]

/- Extend the localization map on the right factor. -/
noncomputable def toAway (s : B) : L ⊗[R] B →ₐ[R] L ⊗[R] Localization.Away s :=
  Algebra.TensorProduct.map (AlgHom.id R L) (IsScalarTower.toAlgHom R B (Localization.Away s))

/- On a pure tensor, localization acts on the second factor: this is
    `Algebra.TensorProduct.map_tmul`. -/
lemma toAway_tmul (s : B) (x : L) (b : B) :
    toAway R L s (x ⊗ₜ[R] b) = x ⊗ₜ[R] algebraMap B (Localization.Away s) b :=
  Algebra.TensorProduct.map_tmul _ _ x b

/- If the denominator acts injectively after base change, so does the localization map. -/
lemma toAway_injective {s : B} (hs : (1 : L) ⊗ₜ[R] s ∈ (L ⊗[R] B)⁰) :
    Function.Injective (toAway R L s) := by
  let e := IsLocalization.Away.tensorProductEquivTMulRight R L s (Localization.Away s)
  have he (x : L ⊗[R] B) : e (toAway R L s x) = algebraMap _ _ x := by
    induction x using TensorProduct.inductionOn with
    | tmul x b => exact IsLocalization.Away.tensorProductEquivTMulRight_tmul B s _ x b
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  intro x y hxy
  apply IsLocalization.injective (Localization.Away ((1 : L) ⊗ₜ[R] s))
    (Submonoid.powers_le.mpr hs)
  rw [← he, ← he, hxy]

/- After localizing a domain, its field fibers on the domain locus are domains as well
    whenever they are nontrivial. -/
private lemma domain_tensor_away (s : B) [IsDomain (L ⊗[R] B)]
    [Nontrivial (L ⊗[R] Localization.Away s)] : IsDomain (L ⊗[R] Localization.Away s) := by
  let e := IsLocalization.Away.tensorProductEquivTMulRight R L s (Localization.Away s)
  let t := (1 : L) ⊗ₜ[R] s
  have : Nontrivial (Localization.Away t) := e.injective.nontrivial
  have ht : t ≠ 0 := by
    intro hz
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
    exact hu.ne_zero (by rw [hz, map_zero])
  have := IsLocalization.Away.isDomain (Localization.Away t) ht
  exact e.toMulEquiv.isDomain (Localization.Away t)

/- Flatness of the quotient by a regular element is sufficient for it to remain regular
    in a field fiber. -/
private lemma regular_of_flat_quotient {s : B} (hs : s ∈ B⁰)
    [Module.Flat R (B ⧸ Ideal.span {s})] : (1 : L) ⊗ₜ[R] s ∈ (L ⊗[R] B)⁰ := by
  let I := Ideal.span {s}
  let π := (Ideal.Quotient.mkₐ R I).toLinearMap
  let g := LinearMap.mul R B s
  have hg : Function.Injective g := (isRegular_iff_mem_nonZeroDivisors.mpr hs).left
  have h : Function.Exact g π := by
    intro x
    change Ideal.Quotient.mk I x = 0 ↔ ∃ y, s * y = x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_def]
    exact exists_congr fun _ ↦ eq_comm
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat π
    (Ideal.Quotient.mkₐ_surjective R I) g hg h L
  have he (x : L ⊗[R] B) : g.lTensor L x = ((1 : L) ⊗ₜ[R] s) * x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply hinj
  rw [he, mul_comm, hx, map_zero]

end Localization

variable [IsDomain R] [IsNoetherianRing R] [IsDomain B] [Algebra.FiniteType R B]

omit [IsDomain B] in
/- Generic flatness of `B / s` makes a fixed non-zero-divisor regular on all the field
    fibres over a principal open, even when the total space is reducible. -/
theorem generically_regular_of_mem {s : B} (hs : s ∈ B⁰) :
    ∃ r : R, r ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L], algebraMap R L r ≠ 0 →
      (1 : L) ⊗ₜ[R] s ∈ (L ⊗[R] B)⁰ := by
  let I := Ideal.span {s}
  obtain ⟨r, hr, hflat⟩ := Module.Flat.exists_ne_zero_flat_localization_tensorProduct
    (A := R) (B := B) (M := B ⧸ I)
  let a := algebraMap R B r
  let C := Localization.Away a
  have hs' : algebraMap B C s ∈ C⁰ := IsLocalization.nonZeroDivisors_le_comap
    (Submonoid.powers a) C hs
  have hf : Module.Flat R (C ⧸ I.map (algebraMap B C)) := Module.Flat.of_linearEquiv
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).restrictScalars R).toLinearEquiv
  unfold I at hf
  rw [Ideal.map_span, Set.image_singleton] at hf
  refine ⟨r, hr, fun L _ _ hL ↦ ?_⟩
  have hu : IsUnit ((1 : L) ⊗ₜ[R] a) := by
    have ee : (1 : L) ⊗ₜ[R] a = algebraMap L (L ⊗[R] B) (algebraMap R L r) := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := L) (B := B) r).symm
    rw [ee]
    exact (isUnit_iff_ne_zero.mpr hL).map _
  have hreg := regular_of_flat_quotient R L hs'
  rw [mem_nonZeroDivisors_iff_right] at hreg ⊢
  intro x hx
  apply toAway_injective R L hu.mem_nonZeroDivisors
  rw [map_zero]
  apply hreg
  simpa only [map_mul, toAway_tmul, map_zero] using congrArg (toAway R L a) hx

/- Integral field fibers persist after inverting a nonzero element of the total space,
    possibly after shrinking the base again. -/
theorem OnOpen.away (h : OnOpen R B) (hi : Function.Injective (algebraMap R B))
    {s : B} (hs : s ≠ 0) : OnOpen R (Localization.Away s) := by
  have : IsDomain (Localization.Away s) := IsLocalization.Away.isDomain _ hs
  have hi' : Function.Injective (algebraMap R (Localization.Away s)) := by
    rw [IsScalarTower.algebraMap_eq R B (Localization.Away s)]
    exact (IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hs))).comp hi
  obtain ⟨r, hr, h₁⟩ := h
  obtain ⟨t, ht, h₂⟩ := nonempty_on_open hi'
  refine ⟨r * t, mul_ne_zero hr ht, fun L _ _ hL ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hL
  have := h₁ L hL.1
  have := h₂ L hL.2
  exact domain_tensor_away R L s

end MathlibExt.GeometricFibres.Internal

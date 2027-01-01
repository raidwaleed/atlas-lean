/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Norm.Transitivity
import MathlibExt.AlgebraicGeometry.Morphisms.Finite.Basic
import MathlibExt.AlgebraicGeometry.PointSectionCoordinates
import MathlibExt.NumberTheory.NumberField.OrderIdeals

/-!
# Independence of the horizontal degree from the integral section

Let `C` be a horizontal curve of a scheme `Y` (`ModelCurve`, `Horizontal`): a closed integral
curve, finite and flat over `ℤ`. Let `L` be a sheaf of modules on `Y` with a hermitian metric on its
restriction to `C`. The degree `horizontalDegree` of a section `s` of this restriction is the
logarithm of the order of the cokernel of `s` on global sections, minus the sum over the complex
points of `C` of the logarithms of the norms of `s`. It is the same for all horizontal sections
(`HorizontalSection`): those that are injective with finite cokernel on global sections and nonzero
at every complex point.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ArithmeticModelCurveDegrees ArithmeticModelHermitianMetrics
open ComplexAnalytification GenericSectionMaps ValuedLineFibres
open scoped nonZeroDivisors

namespace WantedExt.AlgebraicGeometry.HermitianModels

section Points

variable {X : Scheme.{0}} {M : X.Modules}

-- The value of a global function at a complex point.
private def value (p : ComplexPoints (complexScheme X).hom) : Γ(X, ⊤) →+* ℂ :=
  ((p.hom ≫ complexProjection X).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

-- The complex points of an affine scheme are the ring homomorphisms from its functions to `ℂ`.
private theorem value_bijective [IsAffine X] : Function.Bijective (value (X := X)) := by
  refine ⟨fun p q h ↦ ComplexPoints.ext (Limits.pullback.hom_ext (ext_of_isAffine ?_)
    (p.hom_comp.trans q.hom_comp.symm)), fun σ ↦ ?_⟩
  · exact (cancel_mono _).mp (CommRingCat.hom_ext h)
  · let φ : Γ(X, ⊤) ⟶ .of ℂ := CommRingCat.ofHom σ
    let r : Spec (.of ℂ) ⟶ X := Spec.map φ ≫ X.isoSpec.inv
    have hr : r.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom = φ := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
        ← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop_assoc, Scheme.toSpecΓ_isoSpec_inv]
      exact Category.id_comp φ
    let p : ComplexPoints (complexScheme X).hom :=
      ⟨Limits.pullback.lift r (𝟙 _) (specZIsTerminal.hom_ext _ _), Limits.pullback.lift_snd _ _ _⟩
    have hp : p.hom ≫ complexProjection X = r := Limits.pullback.lift_fst _ _ _
    exact ⟨p, by rw [value, hp, hr]; rfl⟩

-- The norm of a global section at a complex point.
private def normAt (H : HermitianLine M) (p : ComplexPoints (complexScheme X).hom)
    (s : Γ(M, ⊤)) : ℝ :=
  (H.metric.fibreNorm (H.dictionary.point p)).norm
    (evaluateSection _ _ _ (complexSection ⊤ s) (H.dictionary.point p) trivial)

private theorem normAt_smul (H : HermitianLine M) (p : ComplexPoints (complexScheme X).hom)
    (a : Γ(X, ⊤)) (s : Γ(M, ⊤)) : normAt H p (a • s) = ‖value p a‖ * normAt H p s := by
  have hp : (complexProjection X).appLE ⊤ _ le_rfl ≫ p.hom.appLE _ ⊤ p.mem_top.ge =
      (p.hom ≫ complexProjection X).appTop :=
    (p.hom.appLE_comp_appLE _ _ _ _ _ _).trans (Scheme.Hom.appLE_eq_app _)
  have hv : ComplexPoints.eval ((complexProjection X).appLE ⊤ _ le_rfl a) p p.mem_top = value p a :=
    congrArg (fun k ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (k a)) hp
  have hs : complexSection ⊤ (a • s) =
      (complexProjection X).appLE ⊤ _ le_rfl a • complexSection ⊤ s := by
    simpa only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      using! (localPullbackSection_smul_of_restrict (complexProjection X) (M := M)
        le_rfl le_rfl s (a • s) a (by simp) le_rfl le_rfl le_rfl le_rfl le_rfl).symm
  unfold normAt
  rw [hs]
  refine (congrArg (H.metric.fibreNorm (H.dictionary.point p)).norm
    (evaluateSection_smul ℂ (complexScheme X) (complexLine M) _ _ _ _)).trans ?_
  rw [FibreNorm.homogeneous]
  congr 1
  refine (@UniformSpace.Completion.norm_coe (Residue ℂ _ (H.dictionary.point p)) _ _).trans ?_
  exact (congrArg norm (H.dictionary.regular _ _ p p.mem_top)).trans (congrArg norm hv)

end Points

section Orders

variable {O : Type*} [CommRing O]

-- A homomorphism to `ℂ` from a domain finite over `ℤ` is injective.
private theorem ringHom_injective [IsDomain O] [Module.Finite ℤ O] (σ : O →+* ℂ) :
    Function.Injective σ := by
  refine (RingHom.injective_iff_ker_eq_bot σ).2 (Ideal.eq_bot_of_under_eq_bot (R := ℤ) ?_)
  ext n
  simp

-- The index of `aO`, for `a ≠ 0`, is the product of `|σ a|` over the homomorphisms `σ : O → ℂ`.
private theorem log_natCard_quotient_span_singleton (K : Type*) [IsDomain O] [Module.Finite ℤ O]
    [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K] [Fintype (O →+* ℂ)] {a : O}
    (ha : a ≠ 0) :
    Real.log (Nat.card (O ⧸ Ideal.span {a})) = ∑ σ : O →+* ℂ, Real.log ‖σ a‖ := by
  have inj := IsFractionRing.injective O K
  have : FaithfulSMul ℤ O := (faithfulSMul_iff_algebraMap_injective ℤ O).2 <|
    .of_comp (f := algebraMap O K) (((algebraMap O K).comp (algebraMap ℤ O)).injective_int)
  have : FiniteDimensional ℚ K := .of_isLocalization ℤ O ℤ⁰
  have : NumberField K := ⟨⟩
  -- The image of `O` in `K` is an order.
  let f := IsScalarTower.toAlgHom ℤ O K
  let e : O ≃ₐ[ℤ] f.range := AlgEquiv.ofInjective f inj
  have hO : NumberField.IsOrder K f.range := by
    refine ⟨?_, .of_field _ _ fun z ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (Algebra.IsIntegral.isIntegral x).map f
    · obtain ⟨x, y, _, h⟩ := IsFractionRing.div_surjective (A := O) z
      exact ⟨e x, e y, h.symm⟩
  have hcard : (Nat.card (O ⧸ Ideal.span {a}) : ℚ) = |Algebra.norm ℚ (algebraMap O K a)| := by
    refine Eq.trans ?_ (hO.natCard_quotient_span_singleton_eq_abs_norm (β := e a) (by simpa))
    exact congrArg _ (Nat.card_congr (Ideal.quotientEquiv _ _ e.toRingEquiv
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)).toEquiv)
  have hsum : ∑ τ : K →ₐ[ℚ] ℂ, Real.log ‖τ (algebraMap O K a)‖ =
      ∑ σ : O →+* ℂ, Real.log ‖σ a‖ := by
    refine Fintype.sum_bijective (fun τ : K →ₐ[ℚ] ℂ ↦ (τ : K →+* ℂ).comp (algebraMap O K))
      ⟨fun _ _ h ↦ ?_, fun σ ↦ ?_⟩ _ _ fun _ ↦ rfl
    · exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext O⁰ h)
    · refine ⟨(IsFractionRing.lift (ringHom_injective σ)).toRatAlgHom, ?_⟩
      ext x
      exact IsFractionRing.lift_algebraMap (ringHom_injective σ) x
  rw [← hsum, ← Real.log_prod fun τ _ ↦ by simpa using ha, ← norm_prod,
    ← Algebra.norm_eq_prod_embeddings ℚ ℂ, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
    Real.norm_eq_abs, ← Rat.cast_abs, ← hcard, Rat.cast_natCast]

-- If the cokernel of `f` is finite, then `f` and `g` have a common nonzero multiple, whose cokernel
-- relates the orders of theirs.
private theorem exists_smul_eq_smul [CharZero O] {N : Type*} [AddCommGroup N] [Module O N]
    (f g : O →ₗ[O] N) (hf : Function.Injective f) (hg : Function.Injective g)
    [Finite (N ⧸ LinearMap.range f)] :
    ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧ a • f 1 = b • g 1 ∧
      Nat.card (O ⧸ Ideal.span {a}) * Nat.card (N ⧸ LinearMap.range f) =
        Nat.card (O ⧸ Ideal.span {b}) * Nat.card (N ⧸ LinearMap.range g) := by
  have index (h : O →ₗ[O] N) (hh : Function.Injective h) (r : O) :
      Nat.card (O ⧸ Ideal.span {r}) * Nat.card (N ⧸ LinearMap.range h) =
        Nat.card (N ⧸ Submodule.span O {h r}) := by
    rw [← Set.image_singleton, ← Submodule.map_span]
    exact (AddSubgroup.index_map_of_injective (f := h.toAddMonoidHom) _ hh).symm
  let n := Nat.card (N ⧸ LinearMap.range f)
  have hn : (n : O) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨a, ha⟩ : g n ∈ LinearMap.range f := by
    rw [← Submodule.Quotient.mk_eq_zero, ← nsmul_one, map_nsmul, Submodule.Quotient.mk_smul]
    exact card_nsmul_eq_zero'
  refine ⟨a, n, ?_, hn, ?_, ?_⟩
  · rintro rfl
    exact hn (hg (by rw [← ha, map_zero, map_zero]))
  · rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ha]
  · rw [index f hf, index g hg, ha]

end Orders

section Degree

variable {Y : Scheme.{0}} {C : ModelCurve Y} {L : Y.Modules}

private def topMap (s : HorizontalSection C L) :
    Γ(C.scheme, ⊤) →ₗ[Γ(C.scheme, ⊤)] Γ(curveLine C L, ⊤) :=
  (s.sectionMap.val.app (op ⊤)).hom

-- The degree computed from a nonzero multiple of a horizontal section.
private theorem horizontalDegree_eq (Q : Horizontal C) (H : HermitianLine (curveLine C L))
    (s : HorizontalSection C L) {a : Γ(C.scheme, ⊤)} (ha : a ≠ 0)
    [Fintype (ComplexPoints (complexScheme C.scheme).hom)] :
    horizontalDegree C L Q H s =
      Real.log ((Nat.card (Γ(C.scheme, ⊤) ⧸ Ideal.span {a}) *
        Nat.card (Γ(curveLine C L, ⊤) ⧸ LinearMap.range (topMap s)) : ℕ)) -
      ∑ p, Real.log (normAt H p (a • topMap s 1)) := by
  have := Q.finite
  have := Q.characteristic
  have : Module.Finite ℤ Γ(C.scheme, ⊤) :=
    (integerMap C.scheme).moduleFinite_appTop (Subsingleton.elim _ _)
  have : IsAffine C.scheme := isAffine_of_isAffineHom (integerMap C.scheme)
  have : Module.Free ℤ Γ(C.scheme, ⊤) := Module.free_of_finite_type_torsion_free'
  have : Finite (Γ(C.scheme, ⊤) ⧸ Ideal.span {a}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using ha)
  have : Finite (Γ(curveLine C L, ⊤) ⧸ LinearMap.range (topMap s)) := s.finite_cokernel
  have : Finite (Γ(C.scheme, ⊤) →+* ℂ) := .of_surjective _ value_bijective.2
  let := Fintype.ofFinite (Γ(C.scheme, ⊤) →+* ℂ)
  have : CharZero (FractionRing Γ(C.scheme, ⊤)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective Γ(C.scheme, ⊤) _)
  have hv (p : ComplexPoints (complexScheme C.scheme).hom) : ‖value p a‖ ≠ 0 :=
    norm_ne_zero_iff.2 ((map_ne_zero_iff _ (ringHom_injective _)).2 ha)
  have hs (p : ComplexPoints (complexScheme C.scheme).hom) : normAt H p (topMap s 1) ≠ 0 :=
    ((H.metric.fibreNorm _).zero _).not.2 (s.nonzero p H.dictionary)
  simp_rw [normAt_smul, Real.log_mul (hv _) (hs _)]
  rw [Finset.sum_add_distrib, value_bijective.sum_comp fun σ ↦ Real.log ‖σ a‖,
    ← log_natCard_quotient_span_singleton (FractionRing Γ(C.scheme, ⊤)) ha, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne'),
    add_sub_add_left_eq_sub, horizontalDegree]
  congr!

end Degree

/-- The literal cokernel and complex-embedding formula is independent of the section. -/
public theorem horizontalDegreeIndependent {Y : Scheme.{0}} (C : ModelCurve Y)
    (L : Y.Modules) (Q : Horizontal C) (H : HermitianLine (curveLine C L))
    (s t : HorizontalSection C L) : horizontalDegree C L Q H s = horizontalDegree C L Q H t := by
  have := Q.characteristic
  have := Q.complex_finite
  let := Fintype.ofFinite (ComplexPoints (complexScheme C.scheme).hom)
  have : Finite (Γ(curveLine C L, ⊤) ⧸ LinearMap.range (topMap s)) := s.finite_cokernel
  obtain ⟨a, b, ha, hb, hab, hcard⟩ :=
    exists_smul_eq_smul (topMap s) (topMap t) s.injective t.injective
  rw [horizontalDegree_eq Q H s ha, horizontalDegree_eq Q H t hb, hab, hcard]

end WantedExt.AlgebraicGeometry.HermitianModels

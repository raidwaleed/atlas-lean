/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
import MathlibExt.Algebra.MvPolynomial.IrreducibleSpecialization
import MathlibExt.FieldTheory.SeparableClosedTensorField
import MathlibExt.Algebra.TensorProduct.Domain
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Geometric integrality for a hypersurface model

An integral tensor square forces all relatively algebraic elements to be constants. For a
hypersurface subalgebra, one can then spread out geometric integrality using specialization
of an absolutely irreducible defining equation.
-/

@[expose] public section

open scoped TensorProduct IntermediateField nonZeroDivisors

namespace MathlibExt.GeometricFibres.Internal

universe u v

/- The field fibers over a principal open containing the generic point are domains. -/
def OnOpen (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] : Prop :=
  ∃ r : R, r ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
    algebraMap R L r ≠ 0 → IsDomain (L ⊗[R] B)

/- If a characteristic-zero field `K` is algebraically closed in `F`, the tensor square
    of `F` over `K` is a domain. Finite generation of the extension is not required. -/
theorem isDomain_tensor_self_of_isAlgClosed_in {K F : Type u} [Field K] [Field F] [CharZero K]
    [Algebra K F] (h : ∀ x : F, IsAlgebraic K x → x ∈ (algebraMap K F).range) :
    IsDomain (F ⊗[K] F) := by
  let L := AlgebraicClosure K
  let A := L ⊗[K] F
  have ha : IsField A := (Algebra.TensorProduct.comm K L F).toMulEquiv.isField
    (Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range K F L
      (fun x hx ↦ h x hx.isIntegral.isAlgebraic))
  let := ha.toField
  have : IsDomain (A ⊗[L] A) := Algebra.TensorProduct.isDomain_of_isAlgClosed_of_field A A
  let e := Algebra.TensorProduct.cancelBaseChange K L L A F
  have : IsDomain (A ⊗[K] F) := e.symm.toMulEquiv.isDomain (A ⊗[L] A)
  let i : F →ₐ[K] A := Algebra.TensorProduct.includeRight
  let j := Algebra.TensorProduct.map i (AlgHom.id K F)
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap i.injective
  exact Function.Injective.isDomain j.toRingHom hj

section Field

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

/- If a field has integral tensor square over `K`, it contains no nontrivial algebraic
    extension of `K`. Indeed the tensor square of any finite subextension would be a field,
    and its two factors would be linearly disjoint even under the same embedding. -/
private theorem algebraic_mem_range (h : IsDomain (F ⊗[K] F)) {x : F} (hx : IsAlgebraic K x) :
    x ∈ (algebraMap K F).range := by
  let E := K⟮x⟯
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let j := Algebra.TensorProduct.map E.val E.val
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat E.val.toLinearMap E.val.toLinearMap
      E.val.injective E.val.injective
  have : IsDomain (E ⊗[K] E) := Function.Injective.isDomain j.toRingHom hj
  have he := Algebra.TensorProduct.isField_of_isAlgebraic K E E (.inl inferInstance)
  have hd := IntermediateField.LinearDisjoint.of_isField' he E.val E.val
  have heq : E.val.fieldRange = ⊥ := hd.eq_bot_of_self
  have hmem : x ∈ E.val.fieldRange := ⟨⟨x, IntermediateField.mem_adjoin_simple_self K x⟩, rfl⟩
  rw [heq] at hmem
  exact IntermediateField.mem_bot.mp hmem

/- Over a field of characteristic zero, an integral tensor square stays integral when
    one factor is replaced by the algebraic closure of the base field. -/
private theorem tensor_closure_domain [CharZero K] (h : IsDomain (F ⊗[K] F)) :
    IsDomain (AlgebraicClosure K ⊗[K] F) := by
  have hf := Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range
    K F (AlgebraicClosure K) (fun _ hx ↦ algebraic_mem_range h hx.isIntegral.isAlgebraic)
  have := hf.isDomain
  exact (Algebra.TensorProduct.comm K (AlgebraicClosure K) F).toMulEquiv.isDomain _

end Field

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]

/- Restrict geometric integrality of the function field to any subalgebra. -/
private theorem subalgebra_tensor_closure [CharZero R] [Algebra (FractionRing R) F]
    [IsScalarTower R (FractionRing R) F] (h : IsDomain (F ⊗[FractionRing R] F))
    (A : Subalgebra R F) : IsDomain (AlgebraicClosure (FractionRing R) ⊗[R] A) := by
  let K := FractionRing R
  let L := AlgebraicClosure K
  have : Module.Flat R K := IsLocalization.flat K R⁰
  have : Module.Flat R L := Module.Flat.trans R K L
  have h₁ : IsDomain (L ⊗[K] F) := tensor_closure_domain h
  let e := IsLocalization.algebraTensorEquiv R⁰ K L F
  have : IsDomain (L ⊗[R] F) := e.symm.toMulEquiv.isDomain _
  let j := Algebra.TensorProduct.map (AlgHom.id R L) A.val
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap A.val.toLinearMap Subtype.val_injective
  exact Function.Injective.isDomain j.toRingHom hj

variable {ι : Type v}

/- Base change of a single polynomial relation is the quotient by its specialization. -/
private noncomputable def hypersurfaceEquiv (L : Type u) [Field L] [Algebra R L]
    (P : MvPolynomial ι R) :
    (L ⊗[R] (MvPolynomial ι R ⧸ Ideal.span {P})) ≃+*
      (MvPolynomial ι L ⧸ Ideal.span {MvPolynomial.map (algebraMap R L) P}) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := ι) R L
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := R) R (MvPolynomial ι R) L
    (Ideal.span {P})).toRingEquiv.trans (Ideal.quotientEquiv _ _ e.toRingEquiv ?_)
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {e (1 ⊗ₜ[R] P)}
  rw [show e (1 ⊗ₜ[R] P) = _ from MvPolynomial.algebraTensorAlgEquiv_tmul R L 1 P, one_smul]

omit [IsDomain R] in
/- Test geometric integrality of a hypersurface on its defining polynomial. -/
private theorem hypersurface_iff [Finite ι] (L : Type u) [Field L] [Algebra R L]
    (P : MvPolynomial ι R) (hp : MvPolynomial.map (algebraMap R L) P ≠ 0) :
    IsDomain (L ⊗[R] (MvPolynomial ι R ⧸ Ideal.span {P})) ↔
      Irreducible (MvPolynomial.map (algebraMap R L) P) := by
  let e := hypersurfaceEquiv L P
  rw [UniqueFactorizationMonoid.irreducible_iff_prime, ← Ideal.span_singleton_prime hp,
    ← Ideal.Quotient.isDomain_iff_prime]
  constructor
  · intro h
    exact e.symm.toMulEquiv.isDomain (L ⊗[R] (MvPolynomial ι R ⧸ Ideal.span {P}))
  · intro h
    exact e.toMulEquiv.isDomain
      (MvPolynomial ι L ⧸ Ideal.span {MvPolynomial.map (algebraMap R L) P})

/- A subalgebra with one equation and integral geometric generic fiber has integral
    field fibers away from one nonzero coefficient on the base. -/
theorem onOpen_of_principal [Finite ι] [CharZero R] [Algebra (FractionRing R) F]
    [IsScalarTower R (FractionRing R) F] (h : IsDomain (F ⊗[FractionRing R] F))
    (φ : MvPolynomial ι R →ₐ[R] F) (P : MvPolynomial ι R) (hp : P ≠ 0)
    (hker : RingHom.ker (RingHomClass.toRingHom φ) = Ideal.span {P}) : OnOpen R φ.range := by
  let e : (MvPolynomial ι R ⧸ Ideal.span {P}) ≃ₐ[R] φ.range :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).trans (Ideal.quotientKerEquivRange φ)
  let e' (L : Type u) [Field L] [Algebra R L] := Algebra.TensorProduct.congr
    (AlgEquiv.refl : L ≃ₐ[R] L) e
  let L := AlgebraicClosure (FractionRing R)
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) L]
    exact (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R _)
  have hp' := (map_ne_zero_iff _ (MvPolynomial.map_injective (σ := ι) _ hi)).mpr hp
  have := subalgebra_tensor_closure h φ.range
  have hirr := (hypersurface_iff L P hp').mp ((e' L).toMulEquiv.isDomain _)
  open MvPolynomial in
  obtain ⟨r, hr, hgood⟩ :=
    exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure.{u,v,u} P hirr
  refine ⟨r, hr, fun E _ _ hE ↦ ?_⟩
  have hE' := hgood E (algebraMap R E) hE
  have := (hypersurface_iff E P hE'.ne_zero).mpr hE'
  exact (e' E).symm.toMulEquiv.isDomain _

end MathlibExt.GeometricFibres.Internal

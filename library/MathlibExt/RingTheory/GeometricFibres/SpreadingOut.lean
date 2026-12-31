/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.GeometricFibres.Model
public import MathlibExt.RingTheory.GeometricFibres.Localization
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Spreading geometric integrality from the generic fiber

For a dominant finite type map of integral affine schemes over a Noetherian normal base of
characteristic zero, a domain tensor square of the function field over the fraction field
of the base gives a dense open with integral field fibres. Over a Dedekind domain this turns
relative algebraic closedness into a criterion for prime ideals to extend to prime ideals.

First pass to a birational hypersurface model. To transfer back to the original algebra,
clear denominators twice, factoring a localization of the original algebra through a
localization of the hypersurface. The resulting injection on field fibers over a dense
open is enough: a subring of a domain is a domain.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

namespace MathlibExt.GeometricFibres.Internal

universe u

variable {R B F : Type u} [CommRing R] [CommRing B] [Algebra R B] [Field F] [Algebra R F]

section Lift

variable (A : Type u) [CommRing A] [IsDomain A] [Algebra R A] [Algebra A F]
  [IsScalarTower R A F] [IsFractionRing A F]

/- A map from a finite type algebra to a fraction field factors through a localization
    at one nonzero element. The map from this localization to the field is injective. -/
private theorem lift_to_away [Algebra.FiniteType R B] (i : B →ₐ[R] F) :
    ∃ s : A, s ≠ 0 ∧ ∃ (j : Localization.Away s →ₐ[R] F), Function.Injective j ∧
      (∀ x : A, j (algebraMap A (Localization.Away s) x) = algebraMap A F x) ∧
      ∃ f : B →ₐ[R] Localization.Away s, ∀ x : B, j (f x) = i x := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := B)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples A⁰ S i
  have hs₀ : (s : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
  let C := Localization.Away (s : A)
  let α := IsScalarTower.toAlgHom R A F
  have hu : IsUnit (α s) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr hs₀)
  let j : C →ₐ[R] F := IsLocalization.Away.liftAlgHom (s : A) hu
  have hj (x : A) : j (algebraMap A C x) = algebraMap A F x :=
    IsLocalization.Away.lift_eq _ hu x
  have hij : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (s : A))
      j.toRingHom).mpr
    intro x y
    change _ ↔ j _ = j _
    rw [hj, hj, (IsFractionRing.injective A F).eq_iff]
    exact (IsLocalization.injective C (Submonoid.powers_le.mpr s.2)).eq_iff
  have hle : (⊤ : Subalgebra R B) ≤ j.range.comap i := by
    rw [← hS]
    apply Algebra.adjoin_le
    intro b hb
    obtain ⟨y, hy⟩ := hs b hb
    obtain ⟨a, ha⟩ := (IsLocalization.Away.algebraMap_isUnit (S := C) (s : A)).exists_right_inv
    change i b ∈ j.range
    refine ⟨a * algebraMap A C y, ?_⟩
    change j (a * algebraMap A C y) = i b
    rw [map_mul j, hj, hy, Algebra.smul_def, ← hj (s : A), ← mul_assoc, ← map_mul j,
      mul_comm a, ha, map_one, one_mul]
  let e := AlgEquiv.ofInjective j hij
  let i' := i.codRestrict j.range (fun b ↦ hle (show b ∈ (⊤ : Subalgebra R B) from trivial))
  refine ⟨s, hs₀, j, hij, hj, e.symm.toAlgHom.comp i', fun b ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (i' b))

end Lift

section Transfer

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra R A] [Algebra A F]
  [IsScalarTower R A F] [IsFractionRing A F]
  [IsDomain B] [Algebra B F] [IsScalarTower R B F] [IsFractionRing B F]
  [Algebra.FiniteType R A] [Algebra.FiniteType R B]

/- Two finite type models in the same fraction field admit a pair of maps factoring
    the canonical map from one model to a principal localization of itself. -/
private theorem factor_away (R A B F : Type u) [CommRing R] [CommRing A] [CommRing B] [Field F]
    [IsDomain A] [IsDomain B] [Algebra R A] [Algebra R B] [Algebra R F] [Algebra A F]
    [Algebra B F] [IsScalarTower R A F] [IsScalarTower R B F] [IsFractionRing A F]
    [IsFractionRing B F] [Algebra.FiniteType R A] [Algebra.FiniteType R B] :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ ∃ (f : B →ₐ[R] Localization.Away a)
      (g : Localization.Away a →ₐ[R] Localization.Away b),
      ∀ x, g (f x) = algebraMap B (Localization.Away b) x := by
  obtain ⟨a, ha, i, -, -, f, hf⟩ := lift_to_away A (IsScalarTower.toAlgHom R B F)
  obtain ⟨b, hb, j, hj, hj', g, hg⟩ := lift_to_away B i
  refine ⟨a, b, ha, hb, f, g, fun x ↦ hj ?_⟩
  rw [hg, hf, hj']
  rfl

omit [IsDomain B] [Algebra.FiniteType R B] in
private theorem tensor_injective_of_factor_away {C : Type u} [CommRing C] [Algebra R C]
    {b : B} (f : B →ₐ[R] C) (g : C →ₐ[R] Localization.Away b)
    (h : ∀ x, g (f x) = algebraMap B (Localization.Away b) x)
    (L : Type u) [Field L] [Algebra R L] (hb : (1 : L) ⊗ₜ[R] b ∈ (L ⊗[R] B)⁰) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R L) f) := by
  let f' := Algebra.TensorProduct.map (AlgHom.id R L) f
  let g' := Algebra.TensorProduct.map (AlgHom.id R L) g
  have e (z : L ⊗[R] B) : g' (f' z) = toAway R L b z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change x ⊗ₜ[R] g (f y) = _
      rw [h, toAway_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  intro x y hxy
  apply toAway_injective R L hb
  rw [← e, ← e, show f' x = f' y from hxy]

include F in
/- The existence of a dense open of integral field fibers passes between finite type
    models of the same function field over a Noetherian integral base. -/
private theorem OnOpen.of_birational [IsDomain R] [IsNoetherianRing R]
    (hA : OnOpen R A) (hi : Function.Injective (algebraMap R B)) : OnOpen R B := by
  have hiF : Function.Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R B F]
    exact (IsFractionRing.injective B F).comp hi
  have hiA : Function.Injective (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R A F] at hiF
    exact Function.Injective.of_comp hiF
  obtain ⟨a, b, ha, hb, f, g, e⟩ := factor_away R A B F
  obtain ⟨r, hr, h₁⟩ := hA.away hiA ha
  obtain ⟨t, ht, h₂⟩ := generically_regular_of_mem (R := R)
    (mem_nonZeroDivisors_of_ne_zero hb)
  refine ⟨r * t, mul_ne_zero hr ht, fun L _ _ hL ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hL
  have := h₁ L hL.1
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id R L) f).toRingHom
    (tensor_injective_of_factor_away f g e L (h₂ L hL.2))

end Transfer

/- Geometric integrality spreads out over a normal Noetherian base when the
function field is regular over the fraction field of the base. -/
private theorem onOpen_of_normal_base [IsDomain R] [IsNoetherianRing R] [CharZero R]
    [IsIntegrallyClosed R] [IsDomain B] [Algebra.FiniteType R B] (F : Type u)
    [Field F] [Algebra R F] [Algebra B F] [IsScalarTower R B F] [IsFractionRing B F]
    [Algebra (FractionRing R) F] [IsScalarTower R (FractionRing R) F]
    (hinj : Function.Injective (algebraMap R B))
    (hgeneric : IsDomain (F ⊗[FractionRing R] F)) : OnOpen R B := by
  have : Algebra.EssFiniteType B F := .of_isLocalization _ B⁰
  have : Algebra.EssFiniteType R F := .comp R B _
  have : Algebra.EssFiniteType (FractionRing R) F := .of_comp R _ _
  obtain ⟨A, _, _, hA⟩ := exists_normal_model hgeneric
  exact hA.of_birational (F := F) hinj

/- A regular function-field extension over a Dedekind base has prime fibres on a
nonempty open, expressed by extension of nonzero prime ideals. -/
theorem prime_fibres_on_open (R A F L : Type u) [CommRing R] [IsDedekindDomain R]
    [CharZero R] [CommRing A] [IsDomain A] [Algebra R A] [Algebra.FiniteType R A]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [Algebra A L] [IsScalarTower R A L] [IsFractionRing A L]
    (hcl : ∀ x : L, IsAlgebraic F x → x ∈ (algebraMap F L).range) :
    ∃ c : R, c ≠ 0 ∧ ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → c ∉ p →
      (p.map (algebraMap R A)).IsPrime := by
  let E := FractionRing R
  let e := FractionRing.algEquiv R F
  let : Algebra E F := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower R E F := IsScalarTower.of_algebraMap_eq (fun x ↦ (e.commutes x).symm)
  let : Algebra E L := ((algebraMap F L).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F L := .of_algebraMap_eq' rfl
  have : IsScalarTower R E L := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R F L, IsScalarTower.algebraMap_apply R E F,
      IsScalarTower.algebraMap_apply E F L]
  have hj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  have hi : Function.Injective (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R A L] at hj
    exact Function.Injective.of_comp hj
  have hgen : IsDomain (L ⊗[E] L) := by
    apply isDomain_tensor_self_of_isAlgClosed_in
    intro x hx
    obtain ⟨y, hy⟩ := hcl x hx.isIntegral.tower_top.isAlgebraic
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, hy⟩
  obtain ⟨c, hc, hopen⟩ := onOpen_of_normal_base L hi hgen
  refine ⟨c, hc, fun p hp hp' hcp ↦ ?_⟩
  have := hp.isMaximal_of_ne_bot hp'
  let := Ideal.Quotient.field p
  have := hopen (R ⧸ p) (fun e ↦ hcp (Ideal.Quotient.eq_zero_iff_mem.mp e))
  apply (Ideal.Quotient.isDomain_iff_prime _).mp
  exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A p).toMulEquiv.isDomain _

end MathlibExt.GeometricFibres.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Lifting residue-field points of flat algebras over a valuation ring

First pass to a domain by flat going down. A Noether normalization of its special fibre lifts to
an injective polynomial subring: by flatness, elements of the algebra whose images in the special
fibre are linearly independent over the residue field are linearly independent over the valuation
ring. The algebra is quasi-finite over these parameters at the specified point. Zariski's main
theorem identifies a neighbourhood there with an open in an integral extension. Going down over the
normal polynomial ring then specializes the parameters to lifts of their residues, keeping the
specified closed point.
-/

namespace ValuationRing
open IsLocalRing MvPolynomial

-- An integral domain integral over an absolutely integrally closed domain adds no elements.
private theorem onto_of_integral (R K D : Type*) [CommRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing D] [IsDomain D] [Algebra R D] [FaithfulSMul R D] [Algebra.IsIntegral R D] :
    Function.Surjective (algebraMap R D) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R D).isDomain _
  intro x
  have hx := Algebra.IsIntegral.isIntegral (R := R) x
  exact minpoly.mem_range_of_degree_eq_one R x <|
    ((minpoly.monic hx).degree_map (algebraMap R K)).symm.trans <|
      IsAlgClosed.degree_eq_one_of_irreducible K <|
        (minpoly.monic hx).irreducible_iff_irreducible_map_fraction_map.mp (minpoly.irreducible hx)

private theorem integral_lift (R K P C k : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing P] [IsIntegrallyClosed P] [CommRing C] [IsDomain C]
    [Algebra P C] [FaithfulSMul P C] [Algebra.IsIntegral P C] [Field k]
    (v : R →+* k) (a : P →+* R) (ha : Function.Surjective a) (b : C →+* k)
    (h : b.comp (algebraMap P C) = v.comp a) :
    ∃ s : C →+* R, s.comp (algebraMap P C) = a ∧ v.comp s = b := by
  let J := RingHom.ker b
  let p := RingHom.ker a
  -- Choose a branch through the given closed point above the lifted parameter values.
  have hp : p ≤ J.under P := by
    intro x hx
    change b (algebraMap P C x) = 0
    change a x = 0 at hx
    rw [show b (algebraMap P C x) = v (a x) from DFunLike.congr_fun h x, hx, map_zero]
  have : p.IsPrime := RingHom.ker_isPrime a
  have : J.IsPrime := RingHom.ker_isPrime b
  obtain ⟨Q, hQ, hprime, hlies⟩ := J.exists_ideal_le_liesOver_of_le (p := p) (q := J.under P) hp
  let D := C ⧸ Q
  let f := (Ideal.Quotient.mk Q).comp (algebraMap P C)
  have hker (x : P) : a x = 0 ↔ f x = 0 :=
    (Q.mem_of_liesOver p x).trans Ideal.Quotient.eq_zero_iff_mem.symm
  let g : R →+* D := a.liftOfSurjective ha ⟨f, fun x => (hker x).1⟩
  have hga (x : P) : g (a x) = f x := a.liftOfSurjective_comp_apply ha _ x
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 <| ha.forall.2 fun x hx =>
    (hker x).2 ((hga x).symm.trans hx)
  have hgint : g.IsIntegral := by
    apply RingHom.IsIntegral.tower_top a g
    rw [show g.comp a = f from RingHom.ext hga]
    exact RingHom.IsIntegral.trans (algebraMap P C) (Ideal.Quotient.mk Q)
      (Algebra.IsIntegral.isIntegral (R := P))
      ((Ideal.Quotient.mk Q).isIntegral_of_surjective Ideal.Quotient.mk_surjective)
  let : Algebra R D := g.toAlgebra
  have : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective R D).2 hg
  have : Algebra.IsIntegral R D := ⟨hgint⟩
  let iso : R ≃+* D := RingEquiv.ofBijective g ⟨hg, onto_of_integral R K D⟩
  let s := iso.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hsa (x : P) : s (algebraMap P C x) = a x := by
    change iso.symm (f x) = a x
    exact iso.symm_apply_eq.mpr (hga x).symm
  refine ⟨s, RingHom.ext hsa, RingHom.ext fun c => ?_⟩
  obtain ⟨x, hx⟩ := ha (s c)
  have hc : f x = Ideal.Quotient.mk Q c := (hga x).symm.trans <| by
    rw [hx]
    exact iso.apply_symm_apply _
  have he : algebraMap P C x - c ∈ Q := Ideal.Quotient.eq.mp hc
  have hb0 : b (algebraMap P C x - c) = 0 := hQ he
  have hb : b (algebraMap P C x) = b c := sub_eq_zero.mp ((map_sub b _ _).symm.trans hb0)
  change v (s c) = b c
  rw [← hx]
  exact (DFunLike.congr_fun h x).symm.trans hb

private theorem quasiFinite_lift (R K P B : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing B] [IsDomain B]
    [Algebra P B] [FaithfulSMul P B] [Algebra.FiniteType P B]
    (a : P →+* R) (ha : Function.Surjective a) (b : B →+* IsLocalRing.ResidueField R)
    (h : b.comp (algebraMap P B) = (IsLocalRing.residue R).comp a)
    [(RingHom.ker b).IsPrime] [Algebra.WeaklyQuasiFiniteAt P (RingHom.ker b)] :
    ∃ s : B →+* R, s.comp (algebraMap P B) = a ∧ (IsLocalRing.residue R).comp s = b := by
  let C := integralClosure P B
  let v := IsLocalRing.residue R
  obtain ⟨r, hr, hbij⟩ := Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt
    (R := P) (RingHom.ker b)
  let bc := b.comp (integralClosure P B).val.toRingHom
  obtain ⟨s₀, hs₀, hv₀⟩ := integral_lift R K P C _ v a ha bc h
  have hr' : b r.val ≠ 0 := hr
  have hu : IsUnit (s₀ r) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp <| by
    change v (s₀ r) ≠ 0
    exact (DFunLike.congr_fun hv₀ r).symm ▸ hr'
  let e := RingEquiv.ofBijective _ hbij
  let F : Localization.Away r →+* R := IsLocalization.Away.lift r hu
  let s := (F.comp e.symm.toRingHom).comp (algebraMap B (Localization.Away r.val))
  have hsC (c : C) : s (c : B) = s₀ c := by
    have he : e (algebraMap C (Localization.Away r) c) =
        algebraMap B (Localization.Away r.val) (c : B) := by
      change (Localization.awayMap (integralClosure P B).val.toRingHom r)
        (algebraMap (integralClosure P B) (Localization.Away r) c) = _
      simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
    change F (e.symm (algebraMap B (Localization.Away r.val) (c : B))) = s₀ c
    rw [← he, e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq _ _ _
  refine ⟨s, RingHom.ext (fun x => (hsC (algebraMap P C x)).trans (DFunLike.congr_fun hs₀ x)),
    RingHom.ext fun x => ?_⟩
  obtain ⟨c, m, hc⟩ := Localization.awayMap_surjective_iff.mp hbij.2 x
  have hc' (c : C) : v (s (c : B)) = b (c : B) :=
    (congrArg v (hsC c)).trans (DFunLike.congr_fun hv₀ c)
  have H := hc' c
  change (c : B) = (r : B) ^ m * x at hc
  simp only [hc, map_mul, map_pow, hc' r] at H
  exact mul_left_cancel₀ (pow_ne_zero m hr') H

/-- Let `R` be a local ring, `B` a flat commutative `R`-algebra, and `D` a commutative algebra over
the residue field of `R`, with compatible `R`-algebra structure. An `R`-algebra map `g` from a
polynomial ring in finitely many variables to `B` is injective if some `R`-algebra map `π : B → D`
and some injective algebra map `u` over the residue field satisfy `π (g Xᵢ) = u Xᵢ` for all `i`. -/
private theorem injective_of_injective_reduction {R B D : Type*} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B] [CommRing D] [Algebra R D]
    [Algebra (ResidueField R) D] [IsScalarTower R (ResidueField R) D]
    {n : ℕ} (g : MvPolynomial (Fin n) R →ₐ[R] B) (π : B →ₐ[R] D)
    (u : MvPolynomial (Fin n) (ResidueField R) →ₐ[ResidueField R] D) (hu : Function.Injective u)
    (h : ∀ i, π (g (X i)) = u (X i)) : Function.Injective g := by
  refine LinearMap.injective_of_linearIndependent (f := g.toLinearMap)
    (basisMonomials (Fin n) R).span_eq <| Module.IsLocalRing.linearIndependent_of_flat _ <|
      .of_comp (Algebra.TensorProduct.lift (Algebra.ofId _ D) π fun _ _ => .all _ _).toLinearMap ?_
  convert (basisMonomials (Fin n) (ResidueField R)).linearIndependent.map' u.toLinearMap
    (LinearMap.ker_eq_bot.2 hu) using 1
  ext m
  simp [-prod_X_pow_eq_monomial, ← prod_X_pow_eq_monomial, h]

private theorem isIntegrallyClosed_mvPolynomial_fin (R : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (n : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

private theorem exists_lift_of_domain (R K B : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Algebra.FiniteType R B]
    (b : B →ₐ[R] ResidueField R) : ∃ s : B →ₐ[R] R, ∀ x, residue R (s x) = b x := by
  classical
  let k := ResidueField R
  let J := (maximalIdeal R).map (algebraMap R B)
  let D := B ⧸ J
  have hJ : J ≤ RingHom.ker b.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun r hr => ?_
    change b (algebraMap R B r) = 0
    simpa [b.commutes] using (residue_eq_zero_iff r).mpr hr
  let β := Ideal.Quotient.lift J b.toRingHom (fun _ hx => hJ hx)
  have : Nontrivial D := β.domain_nontrivial
  let kToD : k →+* D := Ideal.Quotient.lift (maximalIdeal R) (algebraMap R D)
    fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let : Algebra k D := kToD.toAlgebra
  have : IsScalarTower R k D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k D := Algebra.FiniteType.of_restrictScalars_finiteType R k D
  -- Lift a Noether normalization of the special fibre one parameter at a time.
  obtain ⟨d, u, hu, hf⟩ := exists_finite_inj_algHom_of_fg k D
  let P := MvPolynomial (Fin d) R
  have : IsIntegrallyClosed P := isIntegrallyClosed_mvPolynomial_fin R d
  choose y hy using fun i : Fin d => Ideal.Quotient.mk_surjective (u (X i))
  let g : P →ₐ[R] B := MvPolynomial.aeval y
  let π := Ideal.Quotient.mkₐ R J
  let ρ : P →+* MvPolynomial (Fin d) k := MvPolynomial.map (residue R)
  have hπ (i) : π (g (X i)) = u (X i) := (congrArg π (aeval_X y i)).trans (hy i)
  have : Module.Flat R B := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 <|
    Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance
  have hg := injective_of_injective_reduction g π u hu hπ
  let : Algebra P B := g.toRingHom.toAlgebra
  have : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hg
  have : Algebra.FiniteType P B := Algebra.FiniteType.of_restrictScalars_finiteType R P B
  have hFD : (algebraMap P D).Finite := by
    rw [show algebraMap P D = u.toRingHom.comp ρ from MvPolynomial.ringHom_ext
      (fun c => (congrArg π (g.commutes c)).trans <| .symm <|
        (congrArg u (map_C _ c)).trans (u.commutes (residue R c)))
      fun i => (hπ i).trans (congrArg u (map_X _ i)).symm]
    exact RingHom.Finite.comp hf (RingHom.Finite.of_surjective ρ
      (MvPolynomial.map_surjective _ residue_surjective))
  -- The fibre at the given parameters is a quotient of the finite special-fibre algebra.
  let Q := RingHom.ker b.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime (RingHomClass.toRingHom b)
  let H := (Q.under P).map (algebraMap P B)
  have hJH : J ≤ H := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R P B]
    apply Ideal.mem_map_of_mem
    change b (algebraMap P B (algebraMap R P r)) = 0
    rw [← IsScalarTower.algebraMap_apply R P B]
    exact hJ (Ideal.mem_map_of_mem _ hr)
  have hFH : (algebraMap P (B ⧸ H)).Finite :=
    (RingHom.Finite.of_surjective (Ideal.Quotient.factor hJH)
      (Ideal.Quotient.factor_surjective hJH)).comp hFD
  have : Module.Finite P (B ⧸ H) := RingHom.finite_algebraMap.mp hFH
  have : Algebra.WeaklyQuasiFiniteAt P Q := by
    unfold Algebra.WeaklyQuasiFiniteAt Algebra.QuasiFiniteAt
    change Algebra.QuasiFinite P (Localization.AtPrime (Q.map (Ideal.Quotient.mk H)))
    infer_instance
  choose z hz using fun i : Fin d => (residue_surjective (R := R)) (b (y i))
  let a : P →ₐ[R] R := MvPolynomial.aeval z
  have ha : Function.Surjective a := fun r => ⟨C r, a.commutes r⟩
  have hba : b.toRingHom.comp (algebraMap P B) = (residue R).comp a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change b (g (C c)) = residue R (a (C c))
      exact (congrArg b (g.commutes c)).trans <| (b.commutes c).trans
        (congrArg (residue R) (a.commutes c)).symm
    · intro i
      change b (MvPolynomial.aeval y (X i)) = residue R (MvPolynomial.aeval z (X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact (hz i).symm
  obtain ⟨s, hs, hv⟩ := quasiFinite_lift R K P B a.toRingHom ha b.toRingHom hba
  refine ⟨{ toRingHom := s, commutes' := fun r => ?_ }, fun x => DFunLike.congr_fun hv x⟩
  change s (algebraMap R B r) = r
  rw [IsScalarTower.algebraMap_apply R P B]
  exact (DFunLike.congr_fun hs (C r)).trans (a.commutes r)

/-- Every residue-field point of a flat finite-type algebra over a valuation ring with
algebraically closed fraction field lifts to a point over the valuation ring. More precisely,
for any `R`-algebra map `b : B →ₐ[R] ResidueField R`, there exists `s : B →ₐ[R] R` whose
composition with the residue map is `b`.

Sources: W. Gubler, *A guide to tropicalizations*, Proposition 4.14 (the rank-one case);
Stacks Project, §37.52, “Closed points in fibres”, Lemma 37.52.4. The affine algebraic
form for arbitrary valuation rings is proved here. -/
public theorem exists_algHom_lift_residue_of_flat_of_finiteType (R K B : Type*)
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing B] [Algebra R B] [Module.Flat R B] [Algebra.FiniteType R B]
    (b : B →ₐ[R] ResidueField R) : ∃ s : B →ₐ[R] R, ∀ x, residue R (s x) = b x := by
  have : IsIntegrallyClosed R := (ValuationRing.integers R K).isIntegrallyClosed
  let J := RingHom.ker b.toRingHom
  have : J.IsPrime := RingHom.ker_isPrime (RingHomClass.toRingHom b)
  obtain ⟨Q, hQ, hprime, hover⟩ := J.exists_ideal_le_liesOver_of_le
    (p := (⊥ : Ideal R)) (q := J.under R) bot_le
  let b' := Ideal.Quotient.liftₐ Q b (fun _ hx => hQ hx)
  have : FaithfulSMul R (B ⧸ Q) := (faithfulSMul_iff_algebraMap_injective R _).2 <| by
    apply (injective_iff_map_eq_zero _).2
    intro r hr
    have hr' : algebraMap R B r ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hr
    exact (Q.mem_of_liesOver (⊥ : Ideal R) r).2 hr'
  obtain ⟨s, hs⟩ := exists_lift_of_domain R K (B ⧸ Q) b'
  exact ⟨s.comp (Ideal.Quotient.mkₐ R Q), fun x => hs (Ideal.Quotient.mk Q x)⟩

end ValuationRing

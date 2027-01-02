/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Integral

/-!
# A finite coordinate close to a given function

Let `A` be a domain of finite type over a field `K`, integral over `K[h]` for a transcendental `h`.
For `τ ∈ A`, a polynomial `p ≠ 0` and every large `N`, the element `q = τ + (p(h) h) ^ N` is
transcendental, and `A` is finite and free over `K[X]` through `X ↦ q` (`finite_coordinate_of_poly`;
Noether's argument in one variable). For `s ≠ 0` in `A` some `p(h)` with `p ≠ 0` lies in `s A`
(`exists_poly_mem_span`), so `q` can be congruent to `τ` modulo `s`. Such an `h` exists when `A` is
étale over `K[X]` through `X ↦ τ` (`isAlgebraic_of_etale`, `exists_normalization_one`). This is the
generic form of Koizumi's Lemma 5.2.
-/

set_option autoImplicit false

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
open Polynomial

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

omit [IsDomain A] in
/- An element integral over `K[h]` satisfies a monic equation whose coefficients are polynomials in
`h`. -/
private theorem exists_relation_single {h x : A} (hx : IsIntegral (Algebra.adjoin K {h}) x) :
    ∃ (n : ℕ) (Q : Fin n → K[X]), x ^ n + ∑ l : Fin n, aeval h (Q l) * x ^ (l : ℕ) = 0 := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ l, ∃ q : K[X], aeval h q = (p.coeff l : A) := by
    intro l
    have h₁ : ((p.coeff l : Algebra.adjoin K {h}) : A) ∈ (aeval (R := K) h).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (p.coeff l).2
    obtain ⟨q, hq⟩ := h₁
    exact ⟨q, hq⟩
  choose Q hQ using hc
  refine ⟨p.natDegree, fun l => Q l, ?_⟩
  have hs := hp.as_sum
  rw [hs, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hpx
  rw [← hpx, Fin.sum_univ_eq_sum_range (fun l => aeval h (Q l) * x ^ l)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, hQ]
  rfl

/- **A nonzero element integral over `K[h]` divides a nonzero polynomial in `h`.** -/
public theorem exists_poly_mem_span {h s : A} (hs : s ≠ 0)
    (hint : IsIntegral (Algebra.adjoin K {h}) s) :
    ∃ p : K[X], aeval h p ≠ 0 ∧ aeval h p ∈ Ideal.span {s} := by
  obtain ⟨P, hPm, hPs⟩ := hint
  obtain ⟨Q, hPQ, hX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hPm.ne_zero 0
  rw [map_zero, sub_zero] at hPQ hX
  have hQs : aeval s Q = 0 := by
    have h₀ : aeval s P = 0 := hPs
    rw [hPQ, map_mul, map_pow, aeval_X] at h₀
    exact (mul_eq_zero.1 h₀).resolve_left (pow_ne_zero _ hs)
  have hc : Q.coeff 0 ≠ 0 := fun h0 => hX (X_dvd_iff.2 h0)
  have hcs : ((Q.coeff 0 : Algebra.adjoin K {h}) : A) = -(aeval s Q.divX * s) := by
    have h₀ := congrArg (aeval s) (divX_mul_X_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, hQs] at h₀
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h₀
  obtain ⟨p, hp⟩ : ((Q.coeff 0 : Algebra.adjoin K {h}) : A) ∈ (aeval (R := K) h).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (Q.coeff 0).2
  have hp' : aeval h p = ((Q.coeff 0 : Algebra.adjoin K {h}) : A) := hp
  refine ⟨p, ?_, ?_⟩
  · rw [hp']
    exact fun h0 => hc (Subtype.ext h0)
  · rw [hp', hcs]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s))

/- **Perturbation in one variable.** If `x` satisfies a monic equation whose coefficients are
polynomials in `h` of degree less than that of `w ≠ 0`, then `h` is integral over `K[x + w(h)]`. -/
private theorem isIntegral_perturb_single {h x : A} {n : ℕ} (Q : Fin n → K[X])
    (hQ : x ^ n + ∑ l : Fin n, aeval h (Q l) * x ^ (l : ℕ) = 0) {w : K[X]} (hw : w ≠ 0)
    (hdeg : ∀ l, (Q l).natDegree < w.natDegree) :
    IsIntegral (Algebra.adjoin K {x + aeval h w}) h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hQ
  set q := x + aeval h w with hq
  let S := Algebra.adjoin K {q}
  let q' : S := ⟨q, Algebra.subset_adjoin rfl⟩
  let W : S[X] := w.map (algebraMap K S)
  let T : S[X] := C q' - W
  let G : S[X] := T ^ n + ∑ l : Fin n, (Q l).map (algebraMap K S) * T ^ (l : ℕ)
  have hmap (r : K[X]) : aeval h (r.map (algebraMap K S)) = aeval h r := by
    rw [aeval_def, eval₂_map, aeval_def]
    rfl
  have hT : aeval h T = x := by
    simp only [T, W, map_sub, aeval_C, hmap]
    change q - aeval h w = x
    rw [hq, add_sub_cancel_right]
  have hG : aeval h G = 0 := by
    simp only [G, map_add, map_sum, map_mul, map_pow, hT, hmap]
    exact hQ
  set d := w.natDegree with hd
  have hd0 : 0 < d := (Nat.zero_le _).trans_lt (hdeg ⟨0, hn⟩)
  have hWd : W.natDegree = d := natDegree_map _
  have hWdeg : (C q').degree < W.degree := by
    refine degree_C_le.trans_lt ?_
    rw [degree_map, degree_eq_natDegree hw]
    exact_mod_cast hd0
  have hTd : T.natDegree = d := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C, hWd]; exact hd0), hWd]
  have hTl : T.leadingCoeff = -algebraMap K S w.leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt' hWdeg, leadingCoeff_map]
  have hsum : (∑ l : Fin n, (Q l).map (algebraMap K S) * T ^ (l : ℕ)).natDegree < n * d := by
    have hb : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        ((Q l).map (algebraMap K S) * T ^ (l : ℕ)).natDegree ≤ n * d - 1 := by
      intro l _
      refine natDegree_mul_le.trans ?_
      rw [natDegree_map, natDegree_pow, hTd]
      have h1 := hdeg l
      have h2 : (l : ℕ) * d + d ≤ n * d := by
        have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt l.isLt)
        rwa [Nat.succ_mul] at this
      exact Nat.le_sub_one_of_lt (by linarith)
    have h3 := natDegree_sum_le_of_forall_le _ _ hb
    have h4 : 0 < n * d := Nat.mul_pos hn hd0
    omega
  have hTn : (T ^ n).natDegree = n * d := by rw [natDegree_pow, hTd]
  have hlt : (∑ l : Fin n, (Q l).map (algebraMap K S) * T ^ (l : ℕ)).degree < (T ^ n).degree :=
    degree_lt_degree (by rw [hTn]; exact hsum)
  have hGl : G.leadingCoeff = (-algebraMap K S w.leadingCoeff) ^ n := by
    change (T ^ n + _).leadingCoeff = _
    rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_pow, hTl]
  have hu : IsUnit G.leadingCoeff := by
    rw [hGl]
    exact ((IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hw)).map (algebraMap K S)).neg.pow n
  obtain ⟨u, hu'⟩ := hu
  refine ⟨C (↑u⁻¹ : S) * G, monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [← hu']
    exact u.inv_mul
  · change aeval h (C (↑u⁻¹ : S) * G) = 0
    rw [map_mul, hG, mul_zero]

omit [IsDomain A] in
/- Integrality over a subalgebra inside the integral closure of `R` is integrality over `R`. -/
public theorem isIntegral_of_le_integralClosure {R : Type*} [CommRing R] [Algebra R A]
    [Algebra K R] [IsScalarTower K R A] {A₁ : Subalgebra K A}
    (hle : A₁ ≤ (integralClosure R A).restrictScalars K) {a : A} (ha : IsIntegral A₁ a) :
    IsIntegral R a := by
  obtain ⟨P, hP, hPa⟩ := ha
  let φ : A₁ →+* integralClosure R A := (Subalgebra.inclusion hle).toRingHom
  exact isIntegral_trans a ⟨P.map φ, hP.map φ, by rw [eval₂_map]; exact hPa⟩

/- **A finite coordinate from a polynomial in `h`.** Let `A` be a domain of finite type over a
field `K`, integral over `K[h]` for a transcendental `h`. For `τ ∈ A` and `p ≠ 0`, and every large
`N`, the element `q = τ + (p(h) h) ^ N` is transcendental and `A` is finite and free over `K[X]`
through `X ↦ q`. -/
public theorem finite_coordinate_of_poly [Algebra.FiniteType K A] {h : A}
    (hh : Transcendental K h) (hA : Algebra.IsIntegral (Algebra.adjoin K {h}) A) (τ : A)
    {p : K[X]} (hp : p ≠ 0) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      Transcendental K (τ + (aeval h p * h) ^ N) ∧
      letI : Algebra K[X] A := (aeval (τ + (aeval h p * h) ^ N)).toRingHom.toAlgebra
      Module.Finite K[X] A ∧ Module.Free K[X] A := by
  obtain ⟨n, Q, hQ⟩ := exists_relation_single (hA.isIntegral τ)
  let D := Finset.univ.sup fun l => (Q l).natDegree
  refine ⟨D + 1, fun N hN => ?_⟩
  let w : K[X] := (p * X) ^ N
  have hw : w ≠ 0 := pow_ne_zero _ (mul_ne_zero hp X_ne_zero)
  have hwd : w.natDegree = N * (p.natDegree + 1) := by
    rw [natDegree_pow, natDegree_mul hp X_ne_zero, natDegree_X]
  have hdeg : ∀ l, (Q l).natDegree < w.natDegree := fun l => by
    have := Finset.le_sup (f := fun l => (Q l).natDegree) (Finset.mem_univ l)
    rw [hwd]
    nlinarith
  have hwh : aeval h w = (aeval h p * h) ^ N := by
    simp only [w, map_pow, map_mul, aeval_X]
  rw [← hwh]
  set q := τ + aeval h w with hq
  have hhq : IsIntegral (Algebra.adjoin K {q}) h := isIntegral_perturb_single Q hQ hw hdeg
  let S := Algebra.adjoin K {q}
  -- `A` is integral over `K[q]`
  have hAS : Algebra.IsIntegral S A := ⟨fun a => isIntegral_of_le_integralClosure
    (Algebra.adjoin_le (Set.singleton_subset_iff.2 hhq)) (hA.isIntegral a)⟩
  -- so `q` is transcendental
  have hqt : Transcendental K q := by
    intro hqa
    have : Module.Finite K S :=
      Algebra.finite_adjoin_simple_of_isIntegral (IsAlgebraic.isIntegral hqa)
    have : Algebra.FiniteType S A := Algebra.FiniteType.of_restrictScalars_finiteType K S A
    have : Module.Finite S A := Algebra.IsIntegral.finite
    have : Module.Finite K A := Module.Finite.trans S A
    exact hh (IsIntegral.isAlgebraic (IsIntegral.of_finite K h))
  refine ⟨hqt, ?_⟩
  let : Algebra K[X] A := (aeval q).toRingHom.toAlgebra
  have : IsScalarTower K K[X] A := IsScalarTower.of_algebraMap_eq fun c => (aeval_C q c).symm
  have hqX : IsIntegral K[X] q := by
    have h₀ := isIntegral_algebraMap (R := K[X]) (A := A) (x := X)
    rwa [show algebraMap K[X] A X = q from aeval_X q] at h₀
  have : Algebra.IsIntegral K[X] A := ⟨fun a => isIntegral_of_le_integralClosure
    (Algebra.adjoin_le (Set.singleton_subset_iff.2 hqX)) (hAS.isIntegral a)⟩
  have : Algebra.FiniteType K[X] A := Algebra.FiniteType.of_restrictScalars_finiteType K K[X] A
  have : Module.Finite K[X] A := Algebra.IsIntegral.finite
  have : Module.IsTorsionFree K[X] A :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (transcendental_iff_injective.1 hqt)
  exact ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩

/- **Noether normalization in transcendence degree one.** A domain of finite type over a field
`K` that is algebraic over `K[τ]`, for a transcendental `τ`, is integral over `K[h]` for a
transcendental `h`. -/
public theorem exists_normalization_one [Algebra.FiniteType K A] {τ : A}
    (hτ : Transcendental K τ) (halg : Algebra.IsAlgebraic (Algebra.adjoin K {τ}) A) :
    ∃ h : A, Transcendental K h ∧ Algebra.IsIntegral (Algebra.adjoin K {h}) A := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg K A
  let y : Fin s → A := fun i => g (MvPolynomial.X i)
  have hg : g = MvPolynomial.aeval y := MvPolynomial.aeval_unique g
  have hy : Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) A := by
    have hint : g.toRingHom.IsIntegral := hfin.to_isIntegral
    constructor
    intro b
    obtain ⟨p, hp, hpb⟩ := hint b
    let φ : MvPolynomial (Fin s) K →+* Algebra.adjoin K (Set.range y) :=
      ((MvPolynomial.aeval y).codRestrict (Algebra.adjoin K (Set.range y)) (fun q => by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩)).toRingHom
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpb using 2
    rw [hg]
    rfl
  have hind : AlgebraicIndependent K y := by
    rw [AlgebraicIndependent, ← hg]
    exact hinj
  have htb : IsTranscendenceBasis K y :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, inferInstance⟩
  have htτ : IsTranscendenceBasis K (fun _ : Unit => τ) := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨algebraicIndependent_unique_type_iff.mpr hτ, ?_⟩
    rw [Set.range_const]
    exact halg
  have hs : s = 1 := by
    have := htb.lift_cardinalMk_eq htτ
    simpa using this
  subst hs
  refine ⟨y 0, algebraicIndependent_unique_type_iff.mp hind, ⟨fun a => ?_⟩⟩
  refine isIntegral_of_le_integralClosure (Algebra.adjoin_le ?_) (hy.isIntegral a)
  rintro _ ⟨i, rfl⟩
  rw [Subsingleton.elim i 0]
  exact isIntegral_algebraMap (R := Algebra.adjoin K {y 0})
    (x := ⟨y 0, Algebra.subset_adjoin rfl⟩)

omit [Field K] [Algebra K A] in
/- **An étale domain over a domain is algebraic over it**, and the structure map is injective. -/
public theorem isAlgebraic_of_etale (R : Type*) [CommRing R] [IsDomain R] [Algebra R A]
    [Algebra.Etale R A] : Function.Injective (algebraMap R A) ∧ Algebra.IsAlgebraic R A := by
  -- étale, hence flat, hence `R → A` is injective
  have hinj : Function.Injective (algebraMap R A) :=
    (Module.isTorsionFree_iff_algebraMap_injective).1 inferInstance
  refine ⟨hinj, ⟨fun a => ?_⟩⟩
  -- the generic fibre is finite over the fraction field
  let M := nonZeroDivisors R
  let T := Localization (Algebra.algebraMapSubmonoid A M)
  have : Algebra.QuasiFinite R A := inferInstance
  have : Algebra.QuasiFinite R T := inferInstance
  have : Algebra.QuasiFinite (FractionRing R) T :=
    Algebra.QuasiFinite.of_restrictScalars R (FractionRing R) T
  have : Module.Finite (FractionRing R) T := Module.Finite.of_quasiFinite
  obtain ⟨P, hP, hPa⟩ := IsIntegral.of_finite (FractionRing R) (algebraMap A T a)
  let Q := IsLocalization.integerNormalization M P
  have hQ : Q ≠ 0 := by
    rw [Ne, IsLocalization.integerNormalization_eq_zero_iff le_rfl]
    exact hP.ne_zero
  have hQa : aeval (algebraMap A T a) Q = 0 := IsLocalization.integerNormalization_aeval_eq_zero M
    (S := FractionRing R) P hPa
  -- back to `A`, where the image of `M` consists of nonzero elements
  have hT : Function.Injective (algebraMap A T) :=
    IsLocalization.injective (M := Algebra.algebraMapSubmonoid A M) T (by
    rintro _ ⟨m, hm, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hm (hinj (h0.trans (map_zero _).symm)))
  refine ⟨Q, hQ, hT ?_⟩
  rw [map_zero, ← hQa, aeval_algebraMap_apply]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection

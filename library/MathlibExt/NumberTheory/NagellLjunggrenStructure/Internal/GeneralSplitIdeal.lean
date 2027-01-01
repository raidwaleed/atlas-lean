/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField IsCyclotomicExtension Finset Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

variable {p X W c l : ℕ} {L : Type*} [Field L] [NumberField L]

namespace GeneralSplit

private lemma ramified_residue (hp : p.Prime) (hd : p ∣ ∑ i ∈ range p, X ^ i) :
    (p : ℤ) ∣ (X : ℤ) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ i ∈ range p, (X : ZMod p) ^ i = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have he := geom_sum_mul (X : ZMod p) p
  rw [hsum, zero_mul, ZMod.pow_card] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using he.symm)

-- The ramified prime occurs at most once in the geometric sum.
public lemma exponent_coprime (hp : p.Prime) (hp5 : 5 ≤ p) (hl : l.Prime)
    (he : ∑ i ∈ range p, X ^ i = c * W ^ l) : W.Coprime p := by
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hsq : p ^ 2 ∣ ∑ i ∈ range p, X ^ i := by
    rw [he]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow W hl.two_le)) _
  obtain ⟨k, hk⟩ := ramified_residue hp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)
  have hs : (p : ℤ) ^ 2 ∣ ∑ i ∈ range p, (X : ℤ) ^ i := by exact_mod_cast hsq
  have heq : (X : ℤ) = 1 + p * k := sub_eq_iff_eq_add'.mp hk
  have hdif : (p : ℤ) ^ 2 ∣ (∑ i ∈ range p, (X : ℤ) ^ i) - p := by
    rw [heq]
    simpa using odd_sq_dvd_geom_sum₂_sub (1 : ℤ) k (hp.odd_of_ne_two (by omega))
  have h := (dvd_iff_dvd_of_dvd_sub hdif).mp hs
  have hbad : p ^ 2 ∣ p := by exact_mod_cast h
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)))
    (by simpa using Nat.le_of_dvd hp.pos hbad)

-- Evaluate the norm by running over the primitive roots.
public lemma norm_difference [Fact p.Prime] [IsCyclotomicExtension {p} ℚ L]
    {ζ : L} (hz : IsPrimitiveRoot ζ p) (X : ℕ) :
    Algebra.norm ℤ ((X : 𝓞 L) - hz.toInteger) = ((∑ i ∈ range p, X ^ i : ℕ) : ℤ) := by
  classical
  have hi := cyclotomic.irreducible_rat (n := p) (NeZero.pos p)
  let e := hz.embeddingsEquivPrimitiveRoots ℂ hi
  have hr : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  apply (algebraMap ℚ ℂ).injective
  rw [Algebra.norm_eq_prod_embeddings]
  calc
    _ = ∏ μ : ↥(primitiveRoots p ℂ), ((X : ℂ) - μ.val) := by
      refine Fintype.prod_equiv e _ _ (fun σ => ?_)
      simp [e]
      rfl
    _ = (cyclotomic p ℂ).eval (X : ℂ) := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots hr, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      exact Finset.prod_coe_sort _ (fun μ : ℂ => (X : ℂ) - μ)
    _ = _ := by
      simp [cyclotomic_prime, eval_finsetSum]

-- Modulo a, the quotient of X^p - 1 by X - z is congruent to p z^(p-1).
public lemma coprime_complement {R : Type*} [CommRing R] [IsDomain R]
    {a b g z : R} (hp : p ≠ 0) (hz : IsPrimitiveRoot z p) (ha : a ≠ 0)
    (hx : (X : R) - z = g * a) (hg : g ∣ (p : R)) (hc : IsCoprime a (p : R))
    (he : ∑ i ∈ range p, (X : R) ^ i = c * (a * b)) : IsCoprime a b := by
  let S := ∑ i ∈ range p, (X : R) ^ i * z ^ (p - 1 - i)
  have hs : a ∣ S - (p : R) * z ^ (p - 1) := by
    let q := Ideal.Quotient.mk (Ideal.span {a})
    have heq : q X = q z := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      (hx ▸ dvd_mul_left _ _))
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change q S = q _
    unfold S
    rw [RingHom.map_geom_sum₂, heq, geom_sum₂_self, map_mul, map_natCast, map_pow]
  obtain ⟨t, ht⟩ := hs
  have hu := (hz.isUnit hp).pow (p - 1)
  have hcp := (isCoprime_mul_unit_right_right hu a (p : R)).mpr hc
  have hcs : IsCoprime a S := by
    rw [show S = (p : R) * z ^ (p - 1) + a * t from (sub_eq_iff_eq_add'.mp ht)]
    exact hcp.add_mul_left_right _
  have hmul : S * g = c * b * ((X : R) - 1) := by
    apply mul_right_cancel₀ ha
    calc
      _ = (X : R) ^ p - 1 := by
        rw [mul_assoc, ← hx, ← hz.pow_eq_one]
        exact geom_sum₂_mul _ _ _
      _ = _ := by rw [← geom_sum_mul, he]; ring
  exact (hcs.mul_right (hc.of_isCoprime_of_dvd_right hg)).of_isCoprime_of_dvd_right
    (by rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

private lemma principal_power {a b w : 𝓞 L} (h : IsCoprime a b) (he : a * b = w ^ l)
    (hclass : l.Coprime (classNumber L)) : ∃ t : 𝓞 L, Associated (t ^ l) a := by
  have hc := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr h)
  have hi : Ideal.span {a} * Ideal.span {b} = Ideal.span {w} ^ l := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, he]
  obtain ⟨J, hJ⟩ := exists_associated_pow_of_mul_eq_pow (by rw [hc]; exact isUnit_one) hi
  have heq := associated_iff_eq.mp hJ
  have hp : Submodule.IsPrincipal (J ^ l) := by rw [heq]; infer_instance
  have : Submodule.IsPrincipal J := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hclass hp
  refine ⟨Submodule.IsPrincipal.generator J, Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow, Ideal.span_singleton_generator, heq]

-- A factor of norm c, dividing the ramified prime as well as X - ζ.
public lemma choose_factor [Fact p.Prime] [IsCyclotomicExtension {p} ℚ L]
    (hp5 : 5 ≤ p) (hc : c = 1 ∨ c = p) (hd : c ∣ ∑ i ∈ range p, X ^ i)
    {ζ : L} (hz : IsPrimitiveRoot ζ p) :
    ∃ g : 𝓞 L, (g = 1 ∨ g = hz.toInteger - 1) ∧ g ∣ (p : 𝓞 L) ∧
      g ∣ (X : 𝓞 L) - hz.toInteger ∧ Algebra.norm ℤ g = c := by
  rcases hc with rfl | hc
  · exact ⟨1, .inl rfl, one_dvd _, one_dvd _, by simp⟩
  subst c
  have hdiv := hz.toInteger_sub_one_dvd_prime'
  refine ⟨_, .inr rfl, hdiv, ?_, hz.norm_toInteger_sub_one_of_prime_ne_two' (by omega)⟩
  have hx : (p : 𝓞 L) ∣ (X : 𝓞 L) - 1 := by
    simpa using map_dvd (Int.castRingHom (𝓞 L)) (ramified_residue Fact.out hd)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hdiv.trans hx) (dvd_refl (hz.toInteger - 1))

end GeneralSplit

open GeneralSplit

-- Remove the factor over p before extracting the l-th power of a principal ideal.
public theorem general_extract [Fact p.Prime] [IsCyclotomicExtension {p} ℚ L]
    (hp5 : 5 ≤ p) (hx : 2 ≤ X) (hc : c = 1 ∨ c = p) (hl : l.Prime)
    (hclass : l.Coprime (classNumber L)) (he : (X ^ p - 1) / (X - 1) = c * W ^ l)
    {ζ : L} (hz : IsPrimitiveRoot ζ p) :
    ∃ (g b : 𝓞 L) (u : (𝓞 L)ˣ), (g = 1 ∨ g = hz.toInteger - 1) ∧
      (X : 𝓞 L) - hz.toInteger = g * u * b ^ l ∧ (Algebra.norm ℤ b).natAbs = W ∧
      IsCoprime b (p : 𝓞 L) := by
  have hp : p.Prime := Fact.out
  rw [← Nat.geomSum_eq hx] at he
  obtain ⟨g, hg, hgp, ⟨a, hga⟩, hng⟩ := choose_factor hp5 hc (he ▸ dvd_mul_right c (W ^ l)) hz
  have hnorm : Algebra.norm ℤ a = (W : ℤ) ^ l := by
    have h := norm_difference hz X
    rw [hga, map_mul, hng, he, Nat.cast_mul, Nat.cast_pow] at h
    exact mul_left_cancel₀ (show (c : ℤ) ≠ 0 by omega) h
  have hw := exponent_coprime hp hp5 hl he
  have hw0 : W ≠ 0 := fun h => hp.ne_one (by simpa [h] using hw)
  have ha : a ≠ 0 := Algebra.norm_ne_zero_iff.mp (by rw [hnorm]; positivity)
  have hab : a ∣ (W : 𝓞 L) ^ l := by
    apply Ideal.mem_span_singleton.mp
    have h := (Ideal.span {a}).absNorm_mem
    rwa [Ideal.absNorm_span_singleton, hnorm, Int.natAbs_pow, Int.natAbs_natCast,
      Nat.cast_pow] at h
  have hcop : IsCoprime a (p : 𝓞 L) :=
    (hw.cast.pow_left (m := l)).of_isCoprime_of_dvd_left hab
  obtain ⟨d, hd⟩ := hab
  have hcd : IsCoprime a d := by
    apply coprime_complement (c := c) hp.ne_zero hz.toInteger_isPrimitiveRoot ha hga hgp hcop
    rw [← hd]
    exact_mod_cast he
  obtain ⟨b, hb⟩ := principal_power hcd hd.symm hclass
  have hba := (dvd_pow_self b hl.ne_zero).trans hb.dvd
  obtain ⟨u, hu⟩ := hb
  refine ⟨g, b, u, hg, ?_, ?_, hcop.of_isCoprime_of_dvd_left hba⟩
  · rw [hga, ← hu]; ring
  · have hu1 := Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
    have h := congrArg Int.natAbs hnorm
    rw [← hu, map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, hu1, mul_one,
      Int.natAbs_pow, Int.natAbs_natCast] at h
    exact Nat.pow_left_injective hl.ne_zero h

end MetaMathlibExt.NagellLjunggrenStructure.Internal

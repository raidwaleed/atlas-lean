/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.ClassBound
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralSplitIdeal
public import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension IsCMField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

variable {p X l : ℕ} {L : Type*} [Field L] [NumberField L]

namespace GeneralSplit

variable [IsCMField L]

-- Restrict complex conjugation to the integers and forget the base ring.
public abbrev bar (L : Type*) [Field L] [NumberField L] [IsCMField L] : 𝓞 L ≃+* 𝓞 L :=
  (ringOfIntegersComplexConj L).toRingEquiv

private abbrev emb (φ : L →+* ℂ) : 𝓞 L →+* ℂ := φ.comp (algebraMap (𝓞 L) L)

private lemma emb_bar (φ : L →+* ℂ) (a : 𝓞 L) : emb φ (bar L a) = conj (emb φ a) :=
  complexEmbedding_complexConj L φ a

omit [NumberField L] [IsCMField L] in
private lemma emb_inj (φ : L →+* ℂ) : Function.Injective (emb φ) :=
  φ.injective.comp RingOfIntegers.coe_injective

-- A root of unity and its conjugate multiply to one.
public lemma root_bar (φ : L →+* ℂ) {z : 𝓞 L} (hz : IsPrimitiveRoot z p) (hp : p ≠ 0) :
    z * bar L z = 1 := by
  apply emb_inj φ
  rw [map_mul, map_one, emb_bar, Complex.mul_conj',
    (hz.map_of_injective (emb_inj φ)).norm'_eq_one hp]
  simp

-- The quotient of a unit by its conjugate is a (2p)-th root of unity.
public lemma unit_quotient [Fact p.Prime] [IsCyclotomicExtension {p} ℚ L]
    (hp5 : 5 ≤ p) (u : (𝓞 L)ˣ) :
    ∃ t : 𝓞 L, t ^ (2 * p) = 1 ∧ (u : 𝓞 L) = bar L u * t := by
  let w := unitsMulComplexConjInv L u
  have ho : w ^ NumberField.Units.torsionOrder L = 1 := pow_card_eq_one'
  have hp : p.Prime := Fact.out
  have hodd := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega))
  rw [Rat.torsionOrder_eq (n := p), ite_eq_right hodd] at ho
  refine ⟨(w.val : 𝓞 L), ?_, ?_⟩
  · exact congrArg (fun v : NumberField.Units.torsion L => (v.val : 𝓞 L)) ho
  · change (u : 𝓞 L) = ↑(unitsComplexConj L u) * (w.val : 𝓞 L)
    rw [← Units.val_mul]
    exact congrArg Units.val (by simp [w, unitsMulComplexConjInv_apply])

private lemma root_of_coprime_order {R : Type*} [CommMonoid R] {n : ℕ} {w : R}
    (hn : 0 < n) (hw : w ^ n = 1) (hl : l.Coprime n) :
    ∃ v : R, v ^ n = 1 ∧ v ^ l = w := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hn).ne'
  have ht := Nat.ModEq.pow_totient hl
  rw [hk, pow_succ] at ht
  refine ⟨w ^ (l ^ k), ?_, ?_⟩
  · rw [pow_right_comm, hw, one_pow]
  · rw [← pow_mul, pow_eq_pow_of_modEq ht hw, pow_one]

-- Absorb the quotient of a unit and the optional factor over p into an l-th power.
public lemma phase [Fact p.Prime] [IsCyclotomicExtension {p} ℚ L]
    (hp5 : 5 ≤ p) (hl : l.Coprime (2 * p)) (φ : L →+* ℂ) {z g : 𝓞 L}
    (hz : IsPrimitiveRoot z p) (hg : g = 1 ∨ g = z - 1) (u : (𝓞 L)ˣ) :
    ∃ v : 𝓞 L, v ^ (2 * p) = 1 ∧ g * u = bar L (g * u) * v ^ l := by
  obtain ⟨t, ht, hu⟩ := unit_quotient hp5 u
  have hq : ∃ q : 𝓞 L, q ^ (2 * p) = 1 ∧ g = bar L g * q := by
    rcases hg with rfl | rfl
    · exact ⟨1, one_pow _, by simp⟩
    refine ⟨-z, ?_, ?_⟩
    · rw [pow_mul, neg_sq, pow_right_comm, hz.pow_eq_one, one_pow]
    · rw [map_sub, map_one]
      linear_combination root_bar φ hz (by omega)
  obtain ⟨q, hq, hgq⟩ := hq
  have hqt : (q * t) ^ (2 * p) = 1 := by rw [mul_pow, hq, ht, mul_one]
  obtain ⟨v, hv, hvqt⟩ := root_of_coprime_order (by omega) hqt hl
  refine ⟨v, hv, ?_⟩
  rw [map_mul, hvqt]
  calc
    _ = (bar L g * q) * (bar L u * t) := congrArg₂ (· * ·) hgq hu
    _ = _ := by ring

-- Divisors of two distinct factors are coprime away from p.
public lemma distinct_coprime {R : Type*} [CommRing R] [IsDomain R] {z x y : R}
    (hp : p.Prime) (hz : IsPrimitiveRoot z p) {i j : ℕ} (hi : i < p) (hj : j < p)
    (hij : i ≠ j) (hx : x ∣ (X : R) - z ^ i) (hy : y ∣ (X : R) - z ^ j)
    (hcp : IsCoprime x (p : R)) : IsCoprime x y := by
  classical
  have hroot (k : ℕ) : z ^ k ∈ Polynomial.nthRootsFinset p (1 : R) := by
    rw [Polynomial.mem_nthRootsFinset hp.pos, pow_right_comm, hz.pow_eq_one, one_pow]
  have he := hz.nthRootsFinset_pairwise_associated_sub_one_sub_of_prime hp (hroot i)
    (hroot j) (fun h => hij (hz.pow_inj hi hj h))
  have hd := he.dvd'.trans (hz.sub_one_dvd_natCast hp.one_lt)
  obtain ⟨d, hdx⟩ := hx
  have h := (hcp.of_isCoprime_of_dvd_right hd).add_mul_left_right d
  rw [← hdx, sub_add_sub_cancel'] at h
  exact h.of_isCoprime_of_dvd_right hy

private lemma conjugate_pairs (hp : p.Prime) (hp5 : 5 ≤ p) (φ : L →+* ℂ)
    (σ : 𝓞 L ≃+* 𝓞 L) {z b v : 𝓞 L} (hz : IsPrimitiveRoot z p) (hσ : σ z = z ^ 2)
    (hdiv : b ∣ (X : 𝓞 L) - z) (hb : IsCoprime b (p : 𝓞 L)) (hv : IsUnit v) :
    IsCoprime (v * b) (bar L b) ∧ IsCoprime (v * b * bar L b) (σ (v * b * bar L b)) := by
  have h₀ := root_bar φ hz hp.ne_zero
  have hz0 := (hz.isUnit hp.ne_zero).ne_zero
  have h₁ : bar L z = z ^ (p - 1) := by
    apply mul_left_cancel₀ hz0
    rw [h₀, ← pow_succ', Nat.sub_add_cancel hp.pos, hz.pow_eq_one]
  have h₂ : σ (bar L z) = z ^ (p - 2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
    rw [← pow_add, Nat.add_sub_of_le hp.two_le, hz.pow_eq_one, ← hσ, ← map_mul, h₀, map_one]
  have hx : v * b ∣ (X : 𝓞 L) - z ^ 1 := by rwa [pow_one, hv.mul_left_dvd]
  have hy := map_dvd (bar L) hdiv
  have hxy := map_dvd σ hy
  have hxx := map_dvd σ hx
  rw [map_sub, map_natCast, h₁] at hy
  rw [map_sub, map_sub, map_natCast, map_natCast, h₂] at hxy
  rw [pow_one, map_sub, map_natCast, hσ] at hxx
  have hcx := (isCoprime_mul_unit_left_left hv _ _).mpr hb
  have hcy : IsCoprime (bar L b) (p : 𝓞 L) := by
    simpa using hb.map (bar L).toRingHom
  refine ⟨distinct_coprime hp hz (by omega) (by omega) (by omega) hx hy hcx, ?_⟩
  rw [map_mul σ (v * b), IsCoprime.mul_left_iff, IsCoprime.mul_right_iff,
    IsCoprime.mul_right_iff]
  exact ⟨⟨distinct_coprime hp hz (by omega) (by omega) (by omega) hx hxx hcx,
      distinct_coprime hp hz (by omega) (by omega) (by omega) hx hxy hcx⟩,
    distinct_coprime hp hz (by omega) (by omega) (by omega) hy hxx hcy,
    distinct_coprime hp hz (by omega) (by omega) (by omega) hy hxy hcy⟩

private lemma equal_norms {v b : 𝓞 L} (hp : p ≠ 0) (hv : v ^ (2 * p) = 1)
    (ψ : L →+* ℂ) : ‖emb ψ (v * b)‖ = ‖emb ψ (bar L b)‖ := by
  have hnorm : ‖emb ψ v‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show 2 * p ≠ 0 by omega)).mp
    rw [← norm_pow, ← map_pow, hv, map_one, norm_one, one_pow]
  rw [map_mul, norm_mul, hnorm, one_mul, emb_bar, Complex.norm_conj]

private lemma power_ratio {a b v z : 𝓞 L} (ha : a ≠ 0)
    (he : (X : 𝓞 L) - z = a * b ^ l) (hv : a = bar L a * v ^ l) (ψ : L →+* ℂ) :
    (emb ψ (v * b) / emb ψ (bar L b)) ^ l =
      ((X : ℂ) - emb ψ z) / ((X : ℂ) - conj (emb ψ z)) := by
  have hnum : (X : 𝓞 L) - z = bar L a * (v * b) ^ l := by
    rw [he, mul_pow, ← mul_assoc, ← hv]
  have hden : (X : 𝓞 L) - bar L z = bar L a * bar L b ^ l := by
    simpa only [map_sub, map_natCast, map_mul, map_pow] using congrArg (bar L) he
  have hne := (map_ne_zero_iff (emb ψ) (emb_inj ψ)).mpr
    ((map_ne_zero_iff (bar L) (bar L).injective).mpr ha)
  rw [div_pow, ← emb_bar, ← map_natCast (emb ψ), ← map_sub, ← map_sub, hnum, hden]
  simp only [map_mul, map_pow, mul_div_mul_left _ _ hne]

end GeneralSplit

open GeneralSplit

-- Extract the power when the exponent exceeds the class number.
private theorem general_split_of_class {p X W c l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : 2 ≤ X) (hc : c = 1 ∨ c = p) (hl : l.Prime) (hlp : l ≠ p) (hl2 : l ≠ 2)
    (he : (X ^ p - 1) / (X - 1) = c * W ^ l) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] (hclass : classNumber L < l) (φ : L →+* ℂ) :
    ∃ (σ : L ≃ₐ[ℚ] L) (x y : 𝓞 L) (z : ℂ),
      (Algebra.norm ℤ y).natAbs = W ∧ IsCoprime x y ∧
      IsCoprime (x * y) (RingOfIntegers.mapAlgEquiv σ (x * y)) ∧
      (∀ ψ : L →+* ℂ, ‖ψ (x : L)‖ = ‖ψ (y : L)‖) ∧ ‖z‖ = 1 ∧
      (φ (x : L) / φ (y : L)) ^ l = ((X : ℂ) - z) / ((X : ℂ) - conj z) ∧
      (φ (σ (x : L)) / φ (σ (y : L))) ^ l = ((X : ℂ) - z ^ 2) / ((X : ℂ) - conj (z ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCMField L := Rat.isCMField L (S := {p}) ⟨p, rfl, by omega⟩
  have hz := zeta_spec p ℚ L
  let z := hz.toInteger
  have hroot : IsPrimitiveRoot z p := hz.toInteger_isPrimitiveRoot
  have hcℓ := Nat.coprime_of_lt_prime (classNumber_ne_zero L) hclass hl
  obtain ⟨g, b, u, hg, hfac, hn, hb⟩ := general_extract hp5 hx hc hl hcℓ he hz
  have h2p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hl2p := ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).mul_right
    ((Nat.coprime_primes hl hp).mpr hlp)
  obtain ⟨v, hv, hphase⟩ := phase hp5 hl2p φ hroot hg u
  have hunit := IsUnit.of_pow_eq_one hv (by omega)
  have hne : g * (u : 𝓞 L) ≠ 0 := by
    refine mul_ne_zero ?_ u.ne_zero
    rcases hg with rfl | rfl
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (hroot.ne_one hp.one_lt)
  have hdiv : b ∣ (X : 𝓞 L) - z := by
    rw [show (X : 𝓞 L) - z = _ from hfac]
    exact dvd_mul_of_dvd_right (dvd_pow_self b hl.ne_zero) _
  let σ : L ≃ₐ[ℚ] L :=
    fromZetaAut (hz.pow_of_coprime 2 h2p) (Polynomial.cyclotomic.irreducible_rat hp.pos)
  let τ := (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  have hσ : σ (z : L) = (z : L) ^ 2 := fromZetaAut_spec (hz.pow_of_coprime 2 h2p) _
  have hτ : τ z = z ^ 2 := by
    apply RingOfIntegers.ext
    exact hσ.trans (map_pow (algebraMap (𝓞 L) L) z 2).symm
  obtain ⟨hxy, hpair⟩ := conjugate_pairs hp hp5 φ τ hroot hτ hdiv hb hunit
  refine ⟨σ, v * b, bar L b, emb φ z, ?_, hxy, hpair, equal_norms hp.ne_zero hv,
    (hroot.map_of_injective (emb_inj φ)).norm'_eq_one hp.ne_zero,
    power_ratio hne hfac hphase φ, ?_⟩
  · have hbar : Algebra.norm ℤ (bar L b) = Algebra.norm ℤ b :=
      Algebra.norm_eq_of_algEquiv (bar L).toIntAlgEquiv b
    rw [hbar, hn]
  · let ψ := φ.comp σ.toAlgHom.toRingHom
    have hsq : emb ψ z = emb φ z ^ 2 := by
      change φ (σ (z : L)) = φ (z : L) ^ 2
      rw [hσ, map_pow]
    rw [← hsq]
    exact power_ratio hne hfac hphase ψ

public theorem general_split {p X W c l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 2 ≤ X)
    (hc : c = 1 ∨ c = p) (hl : l.Prime) (hlarge : (2 * p) ^ p < l)
    (he : (X ^ p - 1) / (X - 1) = c * W ^ l) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] (φ : L →+* ℂ) :
    ∃ (σ : L ≃ₐ[ℚ] L) (x y : 𝓞 L) (z : ℂ),
      (Algebra.norm ℤ y).natAbs = W ∧ IsCoprime x y ∧
      IsCoprime (x * y) (RingOfIntegers.mapAlgEquiv σ (x * y)) ∧
      (∀ ψ : L →+* ℂ, ‖ψ (x : L)‖ = ‖ψ (y : L)‖) ∧ ‖z‖ = 1 ∧
      (φ (x : L) / φ (y : L)) ^ l = ((X : ℂ) - z) / ((X : ℂ) - conj z) ∧
      (φ (σ (x : L)) / φ (σ (y : L))) ^ l = ((X : ℂ) - z ^ 2) / ((X : ℂ) - conj (z ^ 2)) := by
  have hlt := lt_of_le_of_lt (Nat.le_self_pow hp.ne_zero (2 * p)) hlarge
  exact general_split_of_class hp hp5 hx hc hl (by omega) (by omega) he L
    (lt_of_le_of_lt (class_number_bound hp hp5 L) hlarge) φ

end MetaMathlibExt.NagellLjunggrenStructure.Internal

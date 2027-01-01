/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit23Local
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit23Class
import MathlibExt.NumberTheory.Cyclotomic.QuadraticSubfield
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField IntermediateField ComplexConjugate
open NumberField IsCyclotomicExtension IsCMField Module Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
namespace SmallSplit

open GeneralSplit

variable {X W c : ℕ} {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {23} ℚ L] {ζ : L}

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private lemma ideal_cube (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) (hz : IsPrimitiveRoot ζ 23) :
    ∃ (g y : 𝓞 L) (J : Ideal (𝓞 L)), (g = 1 ∨ g = hz.toInteger - 1) ∧ y ≠ 0 ∧
      (X : 𝓞 L) - hz.toInteger = g * y ∧ J ^ 3 = Ideal.span {y} := by
  rw [← Nat.geomSum_eq hx] at he
  obtain ⟨g, hg, hf⟩ := scaled_factor (by decide) hc he hz
  obtain ⟨y, hy, _, hd⟩ := hf 1 (by decide) (by decide)
  rw [pow_one] at hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hy
    apply diff_ne hx hz.pow_eq_one
    have eq : algebraMap (𝓞 L) L hz.toInteger = ζ := rfl
    simpa only [map_sub, map_zero, map_natCast, eq] using congrArg (algebraMap (𝓞 L) L) hy
  have hg23 : g ∣ (23 : 𝓞 L) := by
    rcases hg with rfl | rfl
    · exact one_dvd _
    · simpa using hz.toInteger_sub_one_dvd_prime'
  have hw := exponent_coprime (by decide) (by decide) Nat.prime_three he
  have h23 : IsCoprime y ((23 : ℕ) : 𝓞 L) := hw.cast.pow_left.of_isCoprime_of_dvd_left hd
  obtain ⟨d, hd⟩ := hd
  have hcop : IsCoprime y d := by
    apply coprime_complement (c := c) (by decide) hz.toInteger_isPrimitiveRoot hy0 hy
      (by simpa using hg23) h23
    rw [← hd]
    exact_mod_cast he
  have hideal := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hcop)
  have hmul : Ideal.span {y} * Ideal.span {d} = Ideal.span {(W : 𝓞 L)} ^ 3 := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hd]
  obtain ⟨J, hJ⟩ := exists_associated_pow_of_mul_eq_pow (by rw [hideal]; exact isUnit_one) hmul
  exact ⟨g, y, J, hg, hy0, hy, associated_iff_eq.mp hJ⟩

section Conjugation

variable [IsCMField L]

private def anti (x : L) := x / complexConj L x

section
omit [IsCyclotomicExtension {23} ℚ L]

private lemma anti_mul (x y : L) : anti (x * y) = anti x * anti y := by
  rw [anti, anti, anti, map_mul, div_mul_div_comm]

private lemma anti_pow (x : L) (n : ℕ) : anti (x ^ n) = anti x ^ n := by
  rw [anti, anti, map_pow, div_pow]

private lemma anti_prod {ι : Type*} (s : Finset ι) (f : ι → L) :
    anti (∏ i ∈ s, f i) = ∏ i ∈ s, anti (f i) := by
  simp only [anti, map_prod, prod_div_distrib]

private lemma bar_root (hz : IsPrimitiveRoot ζ 23) : complexConj L ζ = ζ⁻¹ := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  apply eq_inv_of_mul_eq_one_right
  apply φ.injective
  rw [map_mul, complexEmbedding_complexConj, Complex.mul_conj', map_one,
    (hz.map_of_injective φ.injective).norm'_eq_one (by decide)]
  simp

private lemma quadratic_bar {a : 𝓞 L} (ha : a * (3 - a) = 8) :
    a + bar L a = 3 ∧ a * bar L a = 8 := by
  have hb := congrArg (bar L) ha
  rw [map_mul, map_sub, map_ofNat, map_ofNat] at hb
  have hor : (a - bar L a) * (a + bar L a - 3) = 0 := by linear_combination hb - ha
  have hne : a ≠ bar L a := by
    intro h
    let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
    let e := φ.comp (algebraMap (𝓞 L) L)
    let t := 2 * a - 3
    have ht : t ^ 2 = -23 := by unfold t; linear_combination -4 * ha
    have hct : conj (e t) = e t := by
      have hh : bar L t = t := by unfold t; rw [map_sub, map_mul, map_ofNat, map_ofNat, ← h]
      have he : e (bar L t) = conj (e t) := complexEmbedding_complexConj L φ t
      rwa [hh, eq_comm] at he
    have hneg : e t * conj (e t) = -23 := by rw [hct, ← pow_two, ← map_pow, ht, map_neg, map_ofNat]
    rw [Complex.mul_conj', ← Complex.ofReal_pow] at hneg
    have hreal : ‖e t‖ ^ 2 = (-23 : ℝ) := Complex.ofReal_injective (by simpa using hneg)
    nlinarith [sq_nonneg ‖e t‖]
  have hsum := sub_eq_zero.mp ((mul_eq_zero.mp hor).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨hsum, by rwa [← eq_sub_of_add_eq' hsum] at ha⟩

end

private lemma anti_unit (hz : IsPrimitiveRoot ζ 23) (v : (𝓞 L)ˣ) :
    ∃ t : L, anti ((v : 𝓞 L) : L) = t ^ 3 := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  obtain ⟨t, _, ht⟩ := phase (l := 3) (by decide) (by decide) φ hz.toInteger_isPrimitiveRoot
    (Or.inl (rfl : (1 : 𝓞 L) = 1)) v
  rw [one_mul] at ht
  let e := algebraMap (𝓞 L) L
  have hn : e (bar L v) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (v.isUnit.map (bar L)).ne_zero
  refine ⟨e t, ?_⟩
  change e v / e (bar L v) = e t ^ 3
  rw [div_eq_iff hn, mul_comm, ← map_pow, ← map_mul, ← ht]

-- The translate of the optional ramified factor contributes a cube: (-ζ^8)^3 = -ζ.
private lemma translate (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) (hz : IsPrimitiveRoot ζ 23)
    {g y : 𝓞 L} (hg : g = 1 ∨ g = hz.toInteger - 1) (hy : (X : 𝓞 L) - hz.toInteger = g * y)
    (σ : L ≃+* L) : ∃ v : L, frac X ζ = v ^ 3 * anti (σ (σ (y : L))) := by
  let τ := σ.trans σ
  have ht := hz.map_of_injective τ.injective
  obtain ⟨v, hv⟩ := square_aut_cube hx hc he hz σ
  have h1 : frac X ζ = v ^ 3 * frac X (τ ζ) :=
    ((eq_div_iff (frac_ne hx ht.pow_eq_one)).mp hv).symm
  let e := algebraMap (𝓞 L) L
  have hez : e hz.toInteger = ζ := rfl
  have hfac : (X : L) - τ ζ = τ (e g) * τ (e y) := by
    have hy' : (X : L) - ζ = e g * e y := by
      simpa only [map_mul, map_sub, map_natCast, hez] using congrArg e hy
    simpa only [map_mul, map_sub, map_natCast] using congrArg τ hy'
  have hphase : ∃ w : L, anti (τ (e g)) = w ^ 3 := by
    rcases hg with rfl | rfl
    · exact ⟨1, by simp [anti]⟩
    refine ⟨-(τ ζ ^ 8), ?_⟩
    have hn : τ ζ ≠ 0 := (ht.isUnit (by decide)).ne_zero
    have hn1 : (τ ζ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (ht.inv.ne_one (by decide))
    rw [map_sub, map_one, hez, map_sub, map_one, anti, map_sub, map_one, bar_root ht,
      (show Odd 3 by decide).neg_pow, ← pow_mul, show 8 * 3 = 23 + 1 by rfl,
      pow_succ, ht.pow_eq_one, one_mul, div_eq_iff hn1]
    rw [mul_sub, neg_mul, mul_inv_cancel₀ hn, mul_one]
    ring
  obtain ⟨w, hw⟩ := hphase
  have hsplit : frac X (τ ζ) = anti ((X : L) - τ ζ) := by
    rw [frac, anti, map_sub, map_natCast, bar_root ht]
  refine ⟨v * w, ?_⟩
  rw [h1, hsplit, hfac, anti_mul, hw, mul_pow, mul_assoc]
  rfl

private lemma possible_twist {K : Type} [Field K] [NumberField K] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hd : finrank K L = 11)
    (hK : finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = -23)
    (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23) (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3)
    (hz : IsPrimitiveRoot ζ 23) :
    ∃ (a b : 𝓞 L) (j : ℕ) (u : L), a + b = 3 ∧ a * b = 8 ∧ j < 3 ∧
      u ^ 3 = frac X ζ / ((a : L) / (b : L)) ^ j := by
  classical
  obtain ⟨g, y, J, hg, hy, hfac, hJ⟩ := ideal_cube hx hc he hz
  obtain ⟨a, j, v, b, ha, hj, hprod⟩ := norm_cube_twist hK hθ hy hJ
  have hcard := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hτ (τ : L ≃ₐ[K] L) : ∃ w : L, frac X ζ = w ^ 3 * anti (τ (y : L)) := by
    have hp : τ ^ 11 = 1 := by rw [← hcard]; exact pow_card_eq_one'
    have hsq : τ ^ 6 * τ ^ 6 = τ := by
      rw [← pow_add, show 6 + 6 = 11 + 1 by rfl, pow_succ, hp, one_mul]
    obtain ⟨w, hw⟩ := translate hx hc he hz hg hfac (τ ^ 6).toRingEquiv
    refine ⟨w, ?_⟩
    rw [← hsq, AlgEquiv.mul_apply]
    exact hw
  choose w hw using hτ
  let N := algebraMap K L (Algebra.norm K (y : L))
  have hn : frac X ζ ^ 11 = (∏ τ, w τ) ^ 3 * anti N := by
    calc
      _ = ∏ _ : L ≃ₐ[K] L, frac X ζ := by
        rw [prod_const, card_univ, ← Nat.card_eq_fintype_card, hcard]
      _ = _ := by
        rw [prod_congr rfl (fun τ _ => hw τ), prod_mul_distrib, prod_pow]
        unfold N
        rw [Algebra.norm_eq_prod_automorphisms, anti_prod]
  obtain ⟨t, ht⟩ := anti_unit hz v
  have hcub : anti N * anti (a : L) ^ j = (t * anti (b : L)) ^ 3 := by
    have h := congrArg anti hprod
    rw [anti_mul, anti_mul, anti_pow, anti_pow, ht, ← mul_pow] at h
    exact h
  have heq : frac X ζ ^ 11 * anti (a : L) ^ j =
      ((∏ τ, w τ) * (t * anti (b : L))) ^ 3 := by
    rw [hn, mul_assoc, hcub, ← mul_pow]
  obtain ⟨hs, hm⟩ := quadratic_bar ha
  refine ⟨a, bar L a, j, frac X ζ ^ 4 / ((∏ τ, w τ) * (t * anti (b : L))), hs, hm, hj, ?_⟩
  rw [div_pow, ← heq, ← pow_mul, show 4 * 3 = 11 + 1 by rfl, pow_succ,
    mul_div_mul_left _ _ (pow_ne_zero 11 (frac_ne hx hz.pow_eq_one))]
  rfl

end Conjugation

private lemma canonical_cube (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) {z : CyclotomicField 23 ℚ}
    (hz : IsPrimitiveRoot z 23) : ∃ u, u ^ 3 = frac X z := by
  let F := CyclotomicField 23 ℚ
  have hp : Nat.Prime 23 := by decide
  have hcy : IsCyclotomicExtension {23} ℚ F := CyclotomicField.isCyclotomicExtension 23 ℚ
  have hcm : IsCMField F := Rat.isCMField F (S := {23}) ⟨23, rfl, by decide⟩
  obtain ⟨t, ht⟩ := CyclotomicField.exists_sq_eq_signed_prime 23 hp (by decide)
  let K : IntermediateField ℚ F := ℚ⟮t⟯
  have hK : finrank ℚ K = 2 := by
    unfold K
    rw [CyclotomicField.adjoin_eq_quadratic_subfield 23 hp (by decide) t ht,
      CyclotomicField.finrank_intermediateFieldOfFinrank]
  let θ : K := ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩
  have hθ : θ ^ 2 = -23 := by
    apply (algebraMap K F).injective
    rw [map_pow, map_neg, map_ofNat, show algebraMap K F θ = t from rfl]
    norm_num at ht
    exact ht
  have hdeg := Module.finrank_mul_finrank ℚ K F
  rw [hK, Rat.finrank 23 F, Nat.totient_prime hp] at hdeg
  have hd : finrank K F = 11 := by omega
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {23} ℚ F
  have : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  obtain ⟨a, b, j, u, hs, hm, hj, hu⟩ := possible_twist hd hK hθ hx hc he hz
  have hj0 := local_23 hx hc he hz hs hm hj hu
  exact ⟨u, by simpa only [hj0, pow_zero, div_one] using hu⟩

end SmallSplit

open SmallSplit

-- The exceptional conductor and exponent in small_split.
public theorem split_twenty_three_cube {X W c : ℕ} (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {23} ℚ L] {ζ : L} (hz : IsPrimitiveRoot ζ 23) :
    ∃ U : L, U ^ 3 = ((X : L) - ζ) / ((X : L) - ζ⁻¹) := by
  have : IsCyclotomicExtension {23} ℚ (CyclotomicField 23 ℚ) :=
    CyclotomicField.isCyclotomicExtension 23 ℚ
  let e := IsCyclotomicExtension.algEquiv {23} ℚ (CyclotomicField 23 ℚ) L
  obtain ⟨u, hu⟩ := canonical_cube hx hc he (hz.map_of_injective e.symm.injective)
  refine ⟨e u, ?_⟩
  rw [← map_pow, hu, frac, map_div₀, map_sub, map_sub, map_natCast, map_inv₀,
    AlgEquiv.apply_symm_apply]

end MetaMathlibExt.NagellLjunggrenStructure.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitJacobi
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralSplit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField IsCyclotomicExtension Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit

open GeneralSplit

variable {r a b X W c l : ℕ} {L : Type*} [Field L] [NumberField L]

private lemma order_at_divisor (hr : r.Prime) (hw : W.Coprime r) (hl : 0 < l)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ l) {t : ℕ} (ht : t.Prime) (hd : t ∣ W) :
    IsPrimitiveRoot (X : ZMod t) r := by
  have hdiv : t ∣ ∑ i ∈ range r, X ^ i := by
    rw [he]
    exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ hl.ne')) _
  have hzero : ∑ i ∈ range r, (X : ZMod t) ^ i = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ t).mpr hdiv
  have hx := geom_sum_mul (X : ZMod t) r
  rw [hzero, zero_mul, eq_comm, sub_eq_zero] at hx
  apply IsPrimitiveRoot.iff_orderOf.mpr
  refine ((Nat.dvd_prime hr).mp (orderOf_dvd_iff_pow_eq_one.mpr hx)).resolve_left ?_
  rw [orderOf_eq_one_iff]
  intro hx1
  have htr : t ∣ r := (ZMod.natCast_eq_zero_iff _ t).mp (by simpa [hx1] using hzero)
  exact (ht.coprime_iff_not_dvd.mp (hw.of_dvd_left hd)) htr

private lemma jacobi_product (hr : r.Prime)
    (hx : ∀ t : ℕ, t.Prime → t ∣ W → IsPrimitiveRoot (X : ZMod t) r)
    {z : 𝓞 L} (hz : IsPrimitiveRoot z r) (B : 𝓞 L ≃+* 𝓞 L) (hB : z * B z = 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < r) :
    ∃ J : 𝓞 L, J * B J = W ∧ ∀ i, CarryFree r a b i → ∃ q, (X : 𝓞 L) - z ^ i ∣ J - W * q := by
  induction W using Nat.recOnMul with
  | zero => exact ⟨0, by simp, fun _ _ => ⟨0, by simp⟩⟩
  | one => exact ⟨1, by simp, fun _ _ => ⟨1, by simp⟩⟩
  | prime t ht => exact jacobi_factor hr ht (hx t ht dvd_rfl) hz B hB ha hb hab
  | mul m n ihm ihn =>
    obtain ⟨u, hu, hcu⟩ := ihm fun t ht hd => hx t ht (hd.mul_right _)
    obtain ⟨v, hv, hcv⟩ := ihn fun t ht hd => hx t ht (hd.mul_left _)
    refine ⟨u * v, ?_, ?_⟩
    · rw [map_mul, mul_mul_mul_comm, hu, hv, Nat.cast_mul]
    intro i hi
    obtain ⟨x, hx⟩ := hcu i hi
    obtain ⟨y, hy⟩ := hcv i hi
    refine ⟨x * y, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm (m : 𝓞 L)]
    convert dvd_add (hx.mul_right v) (hy.mul_left ((m : 𝓞 L) * x)) using 1
    ring

private lemma associated_of_norm {P J : 𝓞 L} (hd : P ∣ J) (hP : P ≠ 0)
    (he : (Algebra.norm ℤ P).natAbs = (Algebra.norm ℤ J).natAbs) : Associated J P := by
  obtain ⟨x, rfl⟩ := hd
  have hne := (Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr hP)).ne'
  rw [map_mul, Int.natAbs_mul] at he
  have hx : (Algebra.norm ℤ x).natAbs = 1 := mul_left_cancel₀ hne (he.symm.trans (mul_one _).symm)
  have htop : Ideal.span {x} = ⊤ := Ideal.absNorm_eq_one_iff.mp
    ((Ideal.absNorm_span_singleton x).trans hx)
  exact associated_mul_unit_left P x (Ideal.span_singleton_eq_top.mp htop)

variable [Fact r.Prime] [IsCyclotomicExtension {r} ℚ L]

private lemma jacobi_norm {n : ℕ} (hn : n * 2 = r - 1) {J : 𝓞 L} (B : 𝓞 L ≃+* 𝓞 L)
    (hJ : J * B J = W) : (Algebra.norm ℤ J).natAbs = W ^ n := by
  have hnorm : Algebra.norm ℤ (B J) = Algebra.norm ℤ J :=
    Algebra.norm_eq_of_algEquiv B.toIntAlgEquiv J
  have h := congrArg (Algebra.norm ℤ) hJ
  rw [map_mul, hnorm, ← pow_two, Algebra.norm_natCast, RingOfIntegers.rank,
    Rat.finrank r L, Nat.totient_prime Fact.out, ← hn] at h
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  simpa only [Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul] using congrArg Int.natAbs h

-- The same ramified divisor works for all the nontrivial powers of ζ.
public lemma scaled_factor (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ l) {ζ : L} (hz : IsPrimitiveRoot ζ r) :
    ∃ g : 𝓞 L, (g = 1 ∨ g = hz.toInteger - 1) ∧ ∀ i : ℕ, 0 < i → i < r →
      ∃ y : 𝓞 L, (X : 𝓞 L) - hz.toInteger ^ i = g * y ∧
        (Algebra.norm ℤ y).natAbs = W ^ l ∧ y ∣ (W : 𝓞 L) ^ l := by
  obtain ⟨g, hg, _, hdiv, hgn⟩ := choose_factor hr5 hc (he ▸ dvd_mul_right c (W ^ l)) hz
  refine ⟨g, hg, ?_⟩
  intro i hi hir
  have hgz : g ∣ hz.toInteger - 1 := by rcases hg with h | h <;> simp [h]
  have hgi : g ∣ hz.toInteger ^ i - 1 := by
    simpa only [one_pow] using hgz.trans (sub_dvd_pow_sub_pow hz.toInteger 1 i)
  have hd : g ∣ (X : 𝓞 L) - hz.toInteger ^ i := by
    simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using dvd_sub (dvd_add hdiv hgz) hgi
  obtain ⟨y, hy⟩ := hd
  have hzi := hz.pow_of_coprime i (Nat.coprime_of_lt_prime hi.ne' hir Fact.out).symm
  have hnorm := norm_difference hzi X
  have hpow : hzi.toInteger = hz.toInteger ^ i := by
    exact RingOfIntegers.ext (map_pow (algebraMap (𝓞 L) L) hz.toInteger i).symm
  rw [hpow, hy, map_mul, hgn, he, Nat.cast_mul, Nat.cast_pow] at hnorm
  have hyn : (Algebra.norm ℤ y).natAbs = W ^ l := by
    have h := mul_left_cancel₀ (show (c : ℤ) ≠ 0 by omega) hnorm
    rw [h, Int.natAbs_pow, Int.natAbs_natCast]
  refine ⟨y, hy, hyn, Ideal.mem_span_singleton.mp ?_⟩
  have h := (Ideal.span {y}).absNorm_mem
  rwa [Ideal.absNorm_span_singleton, hyn, Nat.cast_pow] at h

-- The normalized factors for a carry-free half-set are relatively prime and
-- divide J^l. The cardinality of the half-set gives equality of absolute norms.
public lemma half_product (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r) (hl : l.Prime)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ l) {ζ : L} (hz : IsPrimitiveRoot ζ r)
    (B : 𝓞 L ≃+* 𝓞 L) (hB : hz.toInteger * B hz.toInteger = 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < r) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 0 < i ∧ i < r ∧ CarryFree r a b i) (hcard : s.card * 2 = r - 1) :
    ∃ (g J : 𝓞 L) (u : (𝓞 L)ˣ), (g = 1 ∨ g = hz.toInteger - 1) ∧
      ∏ i ∈ s, ((X : 𝓞 L) - hz.toInteger ^ i) = g ^ s.card * u * J ^ l := by
  have hr : r.Prime := Fact.out
  have hw := exponent_coprime hr hr5 hl he
  have hw0 : W ≠ 0 := fun h => hr.ne_one (by simpa [h] using hw)
  obtain ⟨J, hJ, hdiv⟩ := jacobi_product hr (fun _ ht => order_at_divisor hr hw hl.pos he ht)
    hz.toInteger_isPrimitiveRoot B hB ha hb hab
  obtain ⟨g, hg, hpieces⟩ := scaled_factor hr5 hc he hz
  choose! y hy hny hdy using hpieces
  have hd (i : ℕ) (hi : i ∈ s) : y i ∣ (X : 𝓞 L) - hz.toInteger ^ i := by
    rw [hy i (hs i hi).1 (hs i hi).2.1]
    exact dvd_mul_left _ _
  have hpair : (s : Set ℕ).Pairwise (Function.onFun IsCoprime y) := by
    intro i hi j hj hne
    exact distinct_coprime hr hz.toInteger_isPrimitiveRoot (hs i hi).2.1 (hs j hj).2.1 hne
      (hd i hi) (hd j hj) (hw.cast.pow_left.of_isCoprime_of_dvd_left
        (hdy i (hs i hi).1 (hs i hi).2.1))
  have hprod : ∏ i ∈ s, y i ∣ J ^ l := by
    refine prod_dvd_of_coprime hpair fun i hi => ?_
    obtain ⟨q, hq⟩ := hdiv i (hs i hi).2.2
    have h := ((hd i hi).trans hq).trans (sub_dvd_pow_sub_pow J ((W : 𝓞 L) * q) l)
    apply (dvd_iff_dvd_of_dvd_sub h).mpr
    rw [mul_pow]
    exact (hdy i (hs i hi).1 (hs i hi).2.1).mul_right _
  have hnp : (Algebra.norm ℤ (∏ i ∈ s, y i)).natAbs = (W ^ l) ^ s.card := by
    rw [map_prod, Int.natAbs_prod]
    exact (prod_congr rfl fun i hi => hny i (hs i hi).1 (hs i hi).2.1).trans (prod_const _)
  have hne : ∏ i ∈ s, y i ≠ 0 := by
    apply (Algebra.norm_ne_zero_iff (R := ℤ)).mp
    rw [← Int.natAbs_ne_zero, hnp]
    positivity
  have hass := associated_of_norm hprod hne (by
    rw [hnp, map_pow, Int.natAbs_pow, jacobi_norm hcard B hJ, pow_right_comm])
  obtain ⟨u, hu⟩ := hass
  refine ⟨g, J, u, hg, ?_⟩
  rw [prod_congr rfl (fun i hi => hy i (hs i hi).1 (hs i hi).2.1), prod_mul_distrib,
    prod_const, ← hu]
  ring

private lemma phase_product [IsCMField L] (hr5 : 5 ≤ r) (hlc : l.Coprime (2 * r))
    (φ : L →+* ℂ) {z g : 𝓞 L} (hz : IsPrimitiveRoot z r) (hg : g = 1 ∨ g = z - 1)
    (u : (𝓞 L)ˣ) (n : ℕ) :
    ∃ v : 𝓞 L, g ^ n * u = bar L (g ^ n * u) * v ^ l := by
  obtain ⟨v, _, hv⟩ := phase hr5 hlc φ hz hg 1
  obtain ⟨w, _, hw⟩ := phase hr5 hlc φ hz (Or.inl (rfl : (1 : 𝓞 L) = 1)) u
  simp only [Units.val_one, mul_one] at hv
  simp only [one_mul] at hw
  refine ⟨v ^ n * w, ?_⟩
  calc
    _ = (bar L g * v ^ l) ^ n * (bar L u * w ^ l) := congrArg₂ (· * ·) (congrArg (· ^ n) hv) hw
    _ = _ := by rw [map_mul, map_pow, mul_pow, pow_right_comm v, mul_pow]; ring

private lemma quotient_power [IsCMField L] {A d J v : 𝓞 L} (hd : d ≠ 0)
    (hA : A = d * J ^ l) (hv : d = bar L d * v ^ l) :
    ∃ U : L, U ^ l = algebraMap (𝓞 L) L A / algebraMap (𝓞 L) L (bar L A) := by
  let e := algebraMap (𝓞 L) L
  have hn : e (bar L d) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    ((map_ne_zero_iff (bar L) (bar L).injective).mpr hd)
  have hnum : A = bar L d * (v * J) ^ l := by rw [hA, mul_pow, ← mul_assoc, ← hv]
  have hden : bar L A = bar L d * bar L J ^ l := by rw [hA, map_mul, map_pow]
  refine ⟨e (v * J) / e (bar L J), ?_⟩
  change _ = e A / e (bar L A)
  rw [hden, hnum, div_pow]
  simp only [map_mul, map_pow, mul_div_mul_left _ _ hn]

-- The quotient for one half-set, with no principal ideal hypothesis on the field.
public lemma half_quotient (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r) (hl : l.Prime)
    (hlc : l.Coprime (2 * r)) (he : ∑ i ∈ range r, X ^ i = c * W ^ l)
    {ζ : L} (hz : IsPrimitiveRoot ζ r) (ha : 0 < a) (hb : 0 < b) (hab : a + b < r)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i ∧ i < r ∧ CarryFree r a b i)
    (hcard : s.card * 2 = r - 1) :
    ∃ U : L, U ^ l = ∏ i ∈ s, (((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹)) := by
  have : IsCMField L := Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  have hroot := hz.toInteger_isPrimitiveRoot
  have hB := root_bar φ hroot (by omega)
  obtain ⟨g, J, u, hg, hprod⟩ := half_product hr5 hc hl he hz (bar L) hB ha hb hab s hs hcard
  obtain ⟨v, hv⟩ := phase_product hr5 hlc φ hroot hg u s.card
  have hg0 : g ≠ 0 := by
    rcases hg with rfl | rfl
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (hroot.ne_one (by omega))
  obtain ⟨U, hU⟩ := quotient_power (mul_ne_zero (pow_ne_zero _ hg0) u.ne_zero) hprod hv
  have hez : algebraMap (𝓞 L) L hz.toInteger = ζ := rfl
  have hbez : algebraMap (𝓞 L) L (bar L hz.toInteger) = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [map_mul, map_one, hez] using congrArg (algebraMap (𝓞 L) L) hB
  refine ⟨U, ?_⟩
  rw [prod_div_distrib]
  simpa only [map_prod, map_sub, map_natCast, map_pow, hez, hbez, inv_pow] using hU

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit

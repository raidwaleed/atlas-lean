/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitNorm
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitProduct
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension IsCMField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
namespace SmallSplit

open GeneralSplit

variable {r X W c l : ℕ} {L : Type*} [Field L]

-- The geometric sum exceeds the possible coefficient c.
public lemma W_gt_one (hr : 5 ≤ r) (hx : 2 ≤ X) (hc : c = 1 ∨ c = r)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ l) : 1 < W := by
  have hlt : (∑ _ ∈ range r, 1 : ℕ) < ∑ i ∈ range r, X ^ i :=
    sum_lt_sum (fun i _ => Nat.one_le_pow i X (by omega))
      ⟨1, mem_range.mpr (by omega), by rw [pow_one]; omega⟩
  simp only [sum_const, card_range, smul_eq_mul, mul_one, he] at hlt
  by_contra! hw
  have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw l)
  rw [one_pow, mul_one] at this
  omega

private def numIdx (r i : ℕ) (n : ℤ) := if 0 ≤ n then i else r - i

private def denIdx (r i : ℕ) (n : ℤ) := if 0 ≤ n then r - i else i

private lemma pow_comm (x : L) (a : ℤ) (n : ℕ) : (x ^ a) ^ n = (x ^ n) ^ a := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

private lemma signed_factor (a : ℤ) (i : ℕ) (f : ℕ → L) :
    (f i / f (r - i)) ^ a = f (numIdx r i a) ^ a.natAbs / f (denIdx r i a) ^ a.natAbs := by
  rw [← div_pow, ← zpow_natCast]
  by_cases h : 0 ≤ a
  · rw [numIdx, denIdx, ite_eq_left h, ite_eq_left h, Int.natAbs_of_nonneg h]
  · rw [numIdx, denIdx, ite_eq_right h, ite_eq_right h,
      Int.ofNat_natAbs_of_nonpos (le_of_not_ge h), zpow_neg, ← inv_zpow, inv_div]

variable [NumberField L] [IsCMField L] [Fact r.Prime] [IsCyclotomicExtension {r} ℚ L]
  {ζ : L}

-- Pairwise coprime normalized factors realizing all the ratios simultaneously.
public lemma factors (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r) (hl : l.Prime)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ l) (hw : 1 < W) (hz : IsPrimitiveRoot ζ r) :
    ∃ y : ℕ → 𝓞 L, (∀ i, 0 < i → i < r → (Algebra.norm ℤ (y i)).natAbs = W ^ l) ∧
      (∀ i j, 0 < i → i < r → 0 < j → j < r → i ≠ j → IsCoprime (y i) (y j)) ∧
      (∀ i, 0 < i → i < r → c = 1 → bar L (y i) = y (r - i)) ∧
      (∀ i, 0 < i → i < r → ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹) =
        (y i : L) / (y (r - i) : L)) := by
  obtain ⟨g, hg, hpieces⟩ := scaled_factor hr5 hc he hz
  choose! y hy hny hdy using hpieces
  have hr : r.Prime := Fact.out
  have hroot := hz.toInteger_isPrimitiveRoot
  have hcop : IsCoprime ((W : 𝓞 L) ^ l) (r : 𝓞 L) :=
    (exponent_coprime hr hr5 hl he).cast.pow_left
  have hd (i : ℕ) (hi : 0 < i) (hir : i < r) : y i ∣ (X : 𝓞 L) - hz.toInteger ^ i :=
    (hy i hi hir) ▸ dvd_mul_left _ _
  refine ⟨y, hny, ?_, ?_, ?_⟩
  · intro i j hi hir hj hjr hne
    exact distinct_coprime hr hroot hir hjr hne (hd i hi hir) (hd j hj hjr)
      (hcop.of_isCoprime_of_dvd_left (hdy i hi hir))
  · intro i hi hir hc1
    have hg1 : g = 1 := by
      refine hg.resolve_right fun h => ?_
      have hfirst := hy 1 (by decide) hr.one_lt
      rw [pow_one, h] at hfirst
      have hnorm := norm_difference hz X
      rw [hfirst, map_mul, hz.norm_toInteger_sub_one_of_prime_ne_two' (by omega), he,
        hc1, one_mul] at hnorm
      have hnat := congrArg Int.natAbs hnorm
      rw [Int.natAbs_mul, Int.natAbs_natCast, hny 1 (by decide) hr.one_lt,
        Int.natAbs_natCast] at hnat
      exact hr.ne_one (mul_right_cancel₀ (by positivity : W ^ l ≠ 0)
        (hnat.trans (one_mul _).symm))
    let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
    have hb : bar L hz.toInteger ^ i = hz.toInteger ^ (r - i) := by
      apply mul_left_cancel₀ (pow_ne_zero i (hroot.isUnit hr.ne_zero).ne_zero)
      rw [← mul_pow, root_bar φ hroot hr.ne_zero, one_pow, ← pow_add,
        Nat.add_sub_of_le hir.le, hroot.pow_eq_one]
    have h1 := hy i hi hir
    have h2 := hy (r - i) (by omega) (by omega)
    rw [hg1, one_mul] at h1 h2
    rw [← h1, ← h2, map_sub, map_natCast, map_pow, hb]
  · intro i hi hir
    let e := algebraMap (𝓞 L) L
    have hez : e hz.toInteger = ζ := rfl
    have hsub (k : ℕ) (hk : 0 < k) (hkr : k < r) : (X : L) - ζ ^ k = e g * e (y k) := by
      simpa only [map_sub, map_natCast, map_pow, hez, map_mul] using congrArg e (hy k hk hkr)
    have hg0 : g ≠ 0 := hg.elim (fun h => by rw [h]; exact one_ne_zero)
      (fun h => by rw [h]; exact sub_ne_zero.mpr (hroot.ne_one hr.one_lt))
    have hinv : (ζ ^ i)⁻¹ = ζ ^ (r - i) := by
      symm
      apply eq_inv_of_mul_eq_one_right
      rw [← pow_add, Nat.add_sub_of_le hir.le, hz.pow_eq_one]
    rw [hinv, hsub i hi hir, hsub (r - i) (by omega) (by omega),
      mul_div_mul_left _ _ (RingOfIntegers.coe_ne_zero_iff.mpr hg0)]

-- Opposite signs exchange the numerator and denominator, so the indices on the
-- two sides are disjoint, even across different factors.
private lemma products (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r) (hl : l.Prime)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ l) (hw : 1 < W) (hz : IsPrimitiveRoot ζ r)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i ∧ 2 * i < r) (m j : ℕ) (U : ℕ → L)
    (hU : ∀ i ∈ s, U i ^ l = ζ ^ (m * i) * (((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹)))
    (a : ℕ → ℤ) :
    ∃ (B C : 𝓞 L) (T : L), IsCoprime B C ∧ (c = 1 → bar L B = C) ∧ T ^ r = 1 ∧
      (Algebra.norm ℤ B).natAbs = (W ^ (∑ i ∈ s, (a i).natAbs)) ^ l ∧
      (ζ ^ j * ∏ i ∈ s, U i ^ a i) ^ l = T * ((C : L) / (B : L)) := by
  obtain ⟨y, hnorm, hcop, hcj, hratio⟩ := factors hr5 hc hl he hw hz
  let n i := numIdx r i (a i)
  let d i := denIdx r i (a i)
  have hdi (i : ℕ) (hi : i ∈ s) : 0 < d i ∧ d i < r := by
    have := hs i hi
    unfold d denIdx
    split <;> omega
  have hni (i : ℕ) (hi : i ∈ s) : 0 < n i ∧ n i < r := by
    have := hs i hi
    unfold n numIdx
    split <;> omega
  have hdn (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) : d i ≠ n j := by
    have h1 := hs i hi
    have h2 := hs j hj
    by_cases hij : i = j
    · subst j
      unfold d n denIdx numIdx
      split <;> omega
    · unfold d n denIdx numIdx
      split <;> split <;> omega
  let B := ∏ i ∈ s, y (d i) ^ (a i).natAbs
  let C := ∏ i ∈ s, y (n i) ^ (a i).natAbs
  let T := (ζ ^ j) ^ l * ∏ i ∈ s, (ζ ^ (m * i)) ^ a i
  refine ⟨B, C, T, ?_, ?_, ?_, ?_, ?_⟩
  · apply IsCoprime.prod_left
    intro i hi
    apply IsCoprime.prod_right
    intro j hj
    exact (hcop (d i) (n j) (hdi i hi).1 (hdi i hi).2 (hni j hj).1 (hni j hj).2
      (hdn i hi j hj)).pow
  · intro hc1
    unfold B C
    rw [map_prod]
    refine prod_congr rfl fun i hi => ?_
    have hidx : r - d i = n i := by
      have := hs i hi
      unfold d n denIdx numIdx
      split <;> omega
    rw [map_pow, hcj _ (hdi i hi).1 (hdi i hi).2 hc1, hidx]
  · have ht (i : ℕ) : ((ζ ^ (m * i)) ^ a i) ^ r = 1 := by
      rw [pow_comm, pow_right_comm, hz.pow_eq_one, one_pow, one_zpow]
    unfold T
    rw [mul_pow, pow_right_comm, pow_right_comm ζ, hz.pow_eq_one, one_pow, one_pow,
      one_mul, ← prod_pow]
    exact prod_eq_one fun i _ => ht i
  · unfold B
    rw [map_prod, Int.natAbs_prod, pow_right_comm, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i hi => ?_
    rw [map_pow, Int.natAbs_pow, hnorm _ (hdi i hi).1 (hdi i hi).2]
  · let e := algebraMap (𝓞 L) L
    have hterm (i : ℕ) (hi : i ∈ s) : (U i ^ a i) ^ l = (ζ ^ (m * i)) ^ a i *
        ((e (y (n i))) ^ (a i).natAbs / (e (y (d i))) ^ (a i).natAbs) := by
      have hi' := hs i hi
      rw [pow_comm, hU i hi, hratio i hi'.1 (by omega), mul_zpow]
      exact congrArg ((ζ ^ (m * i)) ^ a i * ·) (signed_factor (r := r) (a i) i fun k => e (y k))
    change _ = T * (e C / e B)
    unfold T C B
    rw [mul_pow, ← prod_pow, prod_congr rfl hterm, prod_mul_distrib, prod_div_distrib,
      map_prod, map_prod, mul_assoc]
    simp only [map_pow]

private lemma lower (hr5 : 5 ≤ r) (hl : l.Prime) (hw : 1 < W) (hz : IsPrimitiveRoot ζ r)
    {B C : 𝓞 L} {U : L} (hcop : IsCoprime B C) (hcj : c = 1 → bar L B = C)
    (hn : (Algebra.norm ℤ B).natAbs = W ^ l) (he : (B : L) * U ^ l = (C : L)) :
    1 ≤ (W : ℚ) * |Algebra.norm ℚ (1 - U)| ∧
      (c = 1 → 3 ≤ l → (r : ℚ) ≤ W * |Algebra.norm ℚ (1 - U)|) := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  have hW : 1 < (Algebra.norm ℤ B).natAbs := hn.symm ▸ Nat.one_lt_pow hl.ne_zero hw
  have hb0 : (B : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    (Algebra.norm_ne_zero_iff.mp (Int.natAbs_ne_zero.mp (by omega)))
  have hne : (B : L) - (C : L) ≠ 0 := by
    intro heq
    have hbc := RingOfIntegers.ext (sub_eq_zero.mp heq)
    have hb := hcop.isUnit_of_dvd (dvd_of_eq hbc)
    exact hW.ne' (Int.isUnit_iff_natAbs_eq.mp (hb.map (Algebra.norm ℤ)))
  obtain ⟨D, hD, E, hE⟩ := integral_difference (B := (B : L)) (C := (C : L))
    φ.toIntAlgHom hl.pos B.property C.property hne he
  have hd0 : D ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at hE
    exact (pow_ne_zero l hne) hE.symm
  let q : ℚ := W * |Algebra.norm ℚ (1 - U)|
  have hq : q ^ l = ((Algebra.norm ℤ D).natAbs : ℚ) := by
    have hbn : |Algebra.norm ℚ (B : L)| = (W : ℚ) ^ l := by
      rw [← Algebra.coe_norm_int, ← Int.cast_abs, ← Nat.cast_natAbs, hn, Nat.cast_pow]
    rw [Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]
    change q ^ l = |Algebra.norm ℚ (algebraMap (𝓞 L) L D)|
    rw [hD, map_mul, map_pow, abs_mul, abs_pow, hbn, ← mul_pow]
  have hi : IsIntegral ℤ q := IsIntegral.of_pow hl.pos (by rw [hq]; exact isIntegral_natCast _)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (k : ℚ) = q at hk
  have hkq : (k.natAbs : ℚ) = q := by
    rw [Nat.cast_natAbs, Int.cast_abs, hk, abs_of_nonneg (by unfold q; positivity)]
  have hkn : k.natAbs ^ l = (Algebra.norm ℤ D).natAbs := by
    rw [← hkq] at hq
    exact_mod_cast hq
  have hkpos : 0 < k.natAbs := by
    have := Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr hd0)
    rw [← hkn] at this
    exact Nat.pos_of_ne_zero fun h => (by simp [h, hl.ne_zero] at this)
  change 1 ≤ q ∧ (c = 1 → 3 ≤ l → (r : ℚ) ≤ q)
  rw [← hkq]
  refine ⟨by exact_mod_cast hkpos, ?_⟩
  intro hc hl3
  have hbar : bar L C = B := by
    apply RingOfIntegers.ext
    apply φ.injective
    rw [← hcj hc]
    change φ (complexConj L (complexConj L (B : L))) = φ (B : L)
    rw [complexEmbedding_complexConj, complexEmbedding_complexConj, starRingEnd_self_apply]
  have hd : bar L D = -D := by
    apply RingOfIntegers.coe_injective
    change complexConj L (algebraMap (𝓞 L) L D) = _
    rw [map_neg, hD]
    exact anti_real φ hb0 (congrArg (algebraMap (𝓞 L) L) (hcj hc))
      (congrArg (algebraMap (𝓞 L) L) hbar) (hl.odd_of_ne_two (by omega)) he
  have hdiv := anti_norm hr5 hz (root_bar φ hz.toInteger_isPrimitiveRoot (by omega)) hd
  rw [← hkn] at hdiv
  exact_mod_cast Nat.le_of_dvd hkpos ((Fact.out : r.Prime).dvd_of_dvd_pow hdiv)

private lemma lower_twist (hr5 : 5 ≤ r) (hl : l.Prime) (hw : 1 < W) (hz : IsPrimitiveRoot ζ r)
    {B C : 𝓞 L} {T U : L} (hcop : IsCoprime B C) (hcj : c = 1 → bar L B = C)
    (ht : T ^ r = 1) (hn : (Algebra.norm ℤ B).natAbs = W ^ l)
    (he : U ^ l = T * ((C : L) / (B : L))) :
    1 ≤ (W : ℚ) * |Algebra.norm ℚ (1 - U)| ∧
      (c = 1 → 3 ≤ l → (r : ℚ) ≤ W * |Algebra.norm ℚ (1 - U)|) := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  let e := algebraMap (𝓞 L) L
  obtain ⟨k, _, hk⟩ := hz.eq_pow_of_pow_eq_one ht
  obtain ⟨d, hd⟩ := (Fact.out : r.Prime).odd_of_ne_two (by omega)
  let v := hz.toInteger ^ (k * (d + 1))
  have hv := (hz.toInteger_isPrimitiveRoot.isUnit (by omega)).pow (k * (d + 1))
  have hv' : IsUnit (bar L v) := hv.map (bar L)
  have hvsq : e v ^ 2 = T := by
    have hez : e hz.toInteger = ζ := rfl
    unfold v
    rw [map_pow, hez, pow_mul, hk, ← pow_mul, show (d + 1) * 2 = r + 1 by omega,
      pow_succ, ht, one_mul]
  have hvb : v * bar L v = 1 := by
    unfold v
    rw [map_pow, ← mul_pow, root_bar φ hz.toInteger_isPrimitiveRoot (by omega), one_pow]
  have hbb : bar L (bar L v) = v := by
    apply mul_left_cancel₀ hv'.ne_zero
    rw [← map_mul, hvb, map_one, mul_comm, hvb]
  refine lower (B := bar L v * B) (C := v * C) hr5 hl hw hz ?_ ?_ ?_ ?_
  · exact (isCoprime_mul_units_left hv' hv B C).mpr hcop
  · intro hc
    rw [map_mul, hbb, hcj hc]
  · rw [map_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp (hv'.map (Algebra.norm ℤ)),
      one_mul, hn]
  · have hb0 : e B ≠ 0 := by
      apply RingOfIntegers.coe_ne_zero_iff.mpr
      apply (Algebra.norm_ne_zero_iff (R := ℤ)).mp
      rw [← Int.natAbs_ne_zero, hn]
      positivity
    have hvT : e (bar L v) * T = e v := by
      rw [← hvsq, pow_two, ← mul_assoc, ← map_mul, mul_comm (bar L v), hvb, map_one, one_mul]
    change e _ * U ^ l = e _
    rw [he, map_mul, map_mul]
    change e (bar L v) * e B * (T * (e C / e B)) = _
    rw [mul_mul_mul_comm, hvT, mul_div_cancel₀ _ hb0]

end SmallSplit

open SmallSplit

public theorem split_mono_bound_twist {r X W c l : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hx : 2 ≤ X) (hc : c = 1 ∨ c = r) (hl : l.Prime)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ : L} (hz : IsPrimitiveRoot ζ r)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i ∧ 2 * i < r) (m j : ℕ) (U : ℕ → L)
    (hU : ∀ i ∈ s, U i ^ l = ζ ^ (m * i) * (((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹)))
    (a : ℕ → ℤ) (ha : ∃ i ∈ s, a i ≠ 0) :
    1 ≤ (W : ℚ) ^ (∑ i ∈ s, (a i).natAbs) *
      |Algebra.norm ℚ (1 - ζ ^ j * ∏ i ∈ s, U i ^ a i)| ∧
    (c = 1 → 3 ≤ l → (r : ℚ) ≤ (W : ℚ) ^ (∑ i ∈ s, (a i).natAbs) *
      |Algebra.norm ℚ (1 - ζ ^ j * ∏ i ∈ s, U i ^ a i)|) := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCMField L := Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  rw [← Nat.geomSum_eq hx] at he
  have hw := W_gt_one hr5 hx hc he
  obtain ⟨B, C, T, hcop, hcj, ht, hn, hu⟩ := products hr5 hc hl he hw hz s hs m j U hU a
  have hpos : 0 < ∑ i ∈ s, (a i).natAbs := by
    obtain ⟨i, hi, hai⟩ := ha
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, Int.natAbs_pos.mpr hai⟩
  simpa only [Nat.cast_pow] using
    lower_twist hr5 hl (Nat.one_lt_pow hpos.ne' hw) hz hcop hcj ht hn hu

end MetaMathlibExt.NagellLjunggrenStructure.Internal

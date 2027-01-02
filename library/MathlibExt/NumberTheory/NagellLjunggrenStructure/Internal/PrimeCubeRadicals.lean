/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeDigits
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitProduct
import Mathlib.Tactic.Choose

noncomputable section
open NumberField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {p : ℕ} [Fact p.Prime] {l X W : ℕ} {K : Type*} [Field K]

-- The product with arbitrary integer exponents, before extraction of a root.
@[expose] public def rad (X : ℕ) (ζ : K) (b : Idx p → ℤ) : K :=
  ∏ i : Idx p, ((X : K) - ζ ^ (i : ZMod p).val) ^ b i

public lemma idx_inj : Function.Injective (fun i : Idx p => (i : ZMod p).val) :=
  fun _ _ h => Units.ext (ZMod.val_injective p h)

public lemma idx_pow_neg {ζ : K} (hz : IsPrimitiveRoot ζ p) (i : Idx p) :
    ζ ^ ((-i : Idx p) : ZMod p).val = (ζ ^ (i : ZMod p).val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [idx_neg, ← pow_add, Nat.add_sub_of_le (ZMod.val_lt _).le, hz.pow_eq_one]

private lemma div_idx (a i : Idx p) :
    (i : ZMod p).val * ((a / i : Idx p) : ZMod p).val ≡ (a : ZMod p).val [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_div_eq_div_val,
    mul_div_cancel₀ _ i.ne_zero]

private def plus (a b : Idx p) : Finset (Idx p) := univ.filter fun i => signWord a b i = 1

private lemma complement {a b : Idx p} (hab : (a : ZMod p) + b ≠ 0) :
    (univ.filter fun i => signWord a b i ≠ 1) = (plus a b).image Neg.neg := by
  ext i
  simp only [plus, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    refine ⟨-i, ?_, neg_neg _⟩
    rw [word_odd hab]
    unfold signWord at *
    split <;> omega
  · rintro ⟨j, hj, rfl⟩
    rw [word_odd hab, hj]
    decide

omit [Fact p.Prime] in
private lemma negInj : Function.Injective (Neg.neg : Idx p → Idx p) :=
  (Equiv.neg _).injective

private lemma plus_card {a b : Idx p} (hab : (a : ZMod p) + b ≠ 0) :
    (plus a b).card * 2 = p - 1 := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => signWord a b i = 1)
  rw [complement hab, card_image_of_injective _ (negInj (p := p)),
    card_univ, ZMod.card_units] at h
  rw [mul_two]
  exact h

private lemma plus_product {a b : Idx p} (hab : (a : ZMod p) + b ≠ 0) {ζ : K}
    (hz : IsPrimitiveRoot ζ p) :
    rad X ζ (signWord a b) = ∏ i ∈ plus a b,
      (((X : K) - ζ ^ (i : ZMod p).val) / ((X : K) - (ζ ^ (i : ZMod p).val)⁻¹)) := by
  unfold rad
  rw [← prod_filter_mul_prod_filter_not univ (fun i => signWord a b i = 1), complement hab,
    prod_image (negInj (p := p)).injOn]
  unfold plus
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h := (mem_filter.mp hi).2
  rw [word_odd hab, h, zpow_one, zpow_neg_one, idx_pow_neg hz, div_eq_mul_inv]

variable [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}

private lemma plus_root (hp5 : 5 ≤ p) (hl : l.Prime) (hlc : l.Coprime (2 * p))
    (he : ∑ i ∈ range p, X ^ i = p * W ^ l) (hz : IsPrimitiveRoot ζ p)
    {a b : Idx p} (hab : (a : ZMod p) + b ≠ 0) (hlt : (a : ZMod p).val + (b : ZMod p).val < p) :
    ∃ u : K, u ^ l = rad X ζ (signWord a b) := by
  let s := (plus a b).image (fun i : Idx p => (i : ZMod p).val)
  have hs : ∀ k ∈ s, 0 < k ∧ k < p ∧
      SmallSplit.CarryFree p (a : ZMod p).val (b : ZMod p).val k := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hlt' : ((a / i : Idx p) : ZMod p).val + ((b / i : Idx p) : ZMod p).val < p := by
      have hi' := (mem_filter.mp hi).2
      unfold signWord at hi'
      split at hi' <;> omega
    exact ⟨idx_pos i, ZMod.val_lt _, _, _, idx_pos (a / i), idx_pos (b / i), hlt',
      div_idx a i, div_idx b i⟩
  have hcard : s.card * 2 = p - 1 := by
    unfold s
    rw [card_image_of_injective _ idx_inj, plus_card hab]
  obtain ⟨u, hu⟩ := SmallSplit.half_quotient hp5 (.inr rfl) hl hlc he hz (idx_pos a)
    (idx_pos b) hlt s hs hcard
  rw [plus_product hab hz]
  refine ⟨u, ?_⟩
  unfold s at hu
  rwa [prod_image idx_inj.injOn] at hu

private lemma word_root (hp5 : 5 ≤ p) (hl : l.Prime) (hlc : l.Coprime (2 * p))
    (he : ∑ i ∈ range p, X ^ i = p * W ^ l) (hz : IsPrimitiveRoot ζ p)
    {a b : Idx p} (hab : (a : ZMod p) + b ≠ 0) :
    ∃ u : K, u ^ l = rad X ζ (signWord a b) := by
  by_cases hlt : (a : ZMod p).val + (b : ZMod p).val < p
  · exact plus_root hp5 hl hlc he hz hab hlt
  have hneg : ((-a : Idx p) : ZMod p) + ((-b : Idx p) : ZMod p) ≠ 0 := by
    simpa only [Units.val_neg, ← neg_add, neg_ne_zero] using hab
  have hlt' : ((-a : Idx p) : ZMod p).val + ((-b : Idx p) : ZMod p).val < p := by
    have := idx_sum_ne hab
    have := ZMod.val_lt (a : ZMod p)
    have := ZMod.val_lt (b : ZMod p)
    rw [idx_neg, idx_neg]
    omega
  obtain ⟨u, hu⟩ := plus_root hp5 hl hlc he hz hneg hlt'
  refine ⟨u⁻¹, ?_⟩
  rw [inv_pow, hu]
  simp only [rad, word_flip hab, zpow_neg, prod_inv_distrib, inv_inv]

omit [IsCyclotomicExtension {p} ℚ K] in
public lemma base_ne (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p) (i : Idx p) :
    (X : K) - ζ ^ (i : ZMod p).val ≠ 0 := by
  intro h
  have hp := (Fact.out : p.Prime).ne_zero
  have he := congrArg (· ^ p) (sub_eq_zero.mp h)
  rw [pow_right_comm ζ, hz.pow_eq_one, one_pow] at he
  exact (Nat.one_lt_pow hp hx).ne' (by exact_mod_cast he)

omit [IsCyclotomicExtension {p} ℚ K] in
public lemma rad_ne (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p) (b : Idx p → ℤ) :
    rad X ζ b ≠ 0 := prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (base_ne hx hz i)

omit [IsCyclotomicExtension {p} ℚ K] in
public lemma rad_add (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p) (b c : Idx p → ℤ) :
    rad X ζ (b + c) = rad X ζ b * rad X ζ c := by
  simp only [rad, Pi.add_apply, zpow_add₀ (base_ne hx hz _), prod_mul_distrib]

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
public lemma rad_scale (X : ℕ) (ζ : K) (n : ℕ) (b : Idx p → ℤ) :
    rad X ζ (fun i => (n : ℤ) * b i) = rad X ζ b ^ n := by
  unfold rad
  rw [← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  dsimp only
  rw [mul_comm, zpow_mul, zpow_natCast]

-- Equal residue vectors differ by an integral carry vector.
omit [Fact p.Prime] in
public lemma digit_carry (f g : Idx p → ℤ) (he : ∀ i, (f i : ZMod l) = (g i : ZMod l)) :
    ∃ c : Idx p → ℤ, ∀ i, f i = g i + (l : ℤ) * c i := by
  have hd (i : Idx p) : (l : ℤ) ∣ f i - g i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he, sub_self]
  choose c hc using hd
  exact ⟨c, fun i => sub_eq_iff_eq_add'.mp (hc i)⟩

-- First lift to some integer representatives. This property is closed under
-- addition and multiplication by a lifted scalar, so it suffices on sign words.
private lemma raw_root [Fact l.Prime] (hp5 : 5 ≤ p) (hlc : l.Coprime (2 * p)) (hx : 2 ≤ X)
    (he : ∑ i ∈ range p, X ^ i = p * W ^ l) (hz : IsPrimitiveRoot ζ p) (e : code p l) :
    ∃ (f : Idx p → ℤ) (u : K), (∀ i, (f i : ZMod l) = e.val i) ∧ u ^ l = rad X ζ f := by
  obtain ⟨e, hmem⟩ := e
  change ∃ (f : Idx p → ℤ) (u : K), (∀ i, (f i : ZMod l) = e i) ∧ u ^ l = rad X ζ f
  unfold code at hmem
  induction hmem using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, hab, rfl⟩ := h
    obtain ⟨u, hu⟩ := word_root hp5 Fact.out hlc he hz hab
    exact ⟨signWord a b, u, fun _ => rfl, hu⟩
  | zero => exact ⟨0, 1, by simp, by simp [rad]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨f, u, hf, hu⟩ := ihx
    obtain ⟨g, v, hg, hv⟩ := ihy
    exact ⟨f + g, u * v, by simp [hf, hg], by rw [mul_pow, hu, hv, rad_add hx hz]⟩
  | smul a x _ ih =>
    obtain ⟨f, u, hf, hu⟩ := ih
    refine ⟨fun i => (a.val : ℤ) * f i, u ^ a.val, ?_, ?_⟩
    · intro i
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hf, Pi.smul_apply, smul_eq_mul]
    · rw [pow_right_comm, hu, rad_scale]

public lemma exists_radical [Fact l.Prime] (hp5 : 5 ≤ p) (hlc : l.Coprime (2 * p))
    (hx : 2 ≤ X) (he : ∑ i ∈ range p, X ^ i = p * W ^ l) (hz : IsPrimitiveRoot ζ p)
    (e : code p l) : ∃ u : K, u ^ l = rad X ζ (digit e) := by
  obtain ⟨f, u, hf, hu⟩ := raw_root hp5 hlc hx he hz e
  obtain ⟨c, hc⟩ := digit_carry (l := l) f (digit e) (by simp [hf, digit_cast])
  have hfc : f = digit e + (fun i => (l : ℤ) * c i) := funext hc
  refine ⟨u / rad X ζ c, ?_⟩
  rw [div_pow, hu, hfc, rad_add hx hz, rad_scale, mul_div_cancel_right₀ _
    (pow_ne_zero _ (rad_ne hx hz c))]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

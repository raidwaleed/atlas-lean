/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeRadicals
import Mathlib.Tactic.Choose

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {p l X W : ℕ} {K : Type*} [Field K]

-- Common factors disappear from a monomial of total degree zero.
public lemma degree_zero_prod {ι : Type*} [Fintype ι] {g : K} (hg : g ≠ 0)
    (b : ι → ℤ) (hb : ∑ i, b i = 0) : ∏ i, g ^ b i = 1 := by
  have aux (s : Finset ι) : ∏ i ∈ s, g ^ b i = g ^ (∑ i ∈ s, b i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, zpow_add₀ hg, ih]
  rw [aux, hb, zpow_zero]

variable [Fact p.Prime] [NumberField K] {ζ u : K}

-- Opposite indices have conjugate bases and opposite exponents.
private lemma abs_rad [NeZero l] (hl : Odd l) (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p)
    (e : code p l) (ψ : K →+* ℂ) : ‖ψ (rad X ζ (digit e))‖ = 1 := by
  let f := fun i : Idx p => ψ ((X : K) - ζ ^ (i : ZMod p).val) ^ digit e i
  have he (i : Idx p) : f (-i) = (conj (f i))⁻¹ := by
    have hzn : ‖ψ (ζ ^ (i : ZMod p).val)‖ = 1 := by
      rw [map_pow, norm_pow, (hz.map_of_injective ψ.injective).norm'_eq_one (NeZero.ne p), one_pow]
    unfold f
    rw [digit_odd hl, idx_pow_neg hz, map_sub, map_inv₀, Complex.inv_eq_conj hzn, zpow_neg,
      map_zpow₀, map_sub, map_sub, map_natCast, map_natCast]
  have hprod : ψ (rad X ζ (digit e)) = ∏ i, f i := by simp only [rad, f, map_prod, map_zpow₀]
  have hconj : ψ (rad X ζ (digit e)) = (conj (ψ (rad X ζ (digit e))))⁻¹ := by
    rw [hprod, map_prod, ← prod_inv_distrib]
    exact (Fintype.prod_equiv (Equiv.neg (Idx p)) _ _ (fun i => he i |>.symm)).symm
  have hn := (map_ne_zero_iff ψ ψ.injective).mpr (rad_ne hx hz (digit e))
  have h := congrArg norm hconj
  rw [norm_inv, Complex.norm_conj] at h
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [pow_two, one_pow]
  exact (congrArg (‖ψ (rad X ζ (digit e))‖ * ·) h).trans
    (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn))

variable [IsCyclotomicExtension {p} ℚ K]

-- In K the l-th root is unique when l is coprime to 2p.
public lemma radical_unique (hlc : l.Coprime (2 * p)) (hl : 0 < l)
    {v : K} (h : u ^ l = v ^ l) : u = v := by
  by_cases hv : v = 0
  · rw [hv, zero_pow hl.ne'] at h
    exact ((pow_eq_zero_iff hl.ne').mp h).trans hv.symm
  have hp : (u / v) ^ l = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hv)]
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hp
  have : NeZero (orderOf (u / v)) := ⟨ne_zero_of_dvd_ne_zero hl.ne' hd⟩
  have htor := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
    (IsPrimitiveRoot.orderOf (u / v))
  rw [Rat.torsionOrder_eq (n := p)] at htor
  have hd' : orderOf (u / v) ∣ 2 * p := by
    split at htor
    · exact htor.mul_left _
    · exact htor
  exact (div_eq_one_iff_eq hv).mp (orderOf_eq_one_iff.mp ((hlc.of_dvd_left hd).eq_one_of_dvd hd'))

private lemma normalized_family (hp5 : 5 ≤ p) (hl : l.Prime) (hx : 2 ≤ X)
    (he : ∑ i ∈ range p, X ^ i = p * W ^ l) (hz : IsPrimitiveRoot ζ p) :
    ∃ (y : Idx p → 𝓞 K) (g : K), g ≠ 0 ∧ (∀ i, (y i : K) ≠ 0) ∧
      (∀ i : Idx p, (X : K) - ζ ^ (i : ZMod p).val = g * (y i : K)) ∧
      (∏ i, y i) ∣ (W : 𝓞 K) ^ l := by
  obtain ⟨g, hg, hf⟩ := SmallSplit.scaled_factor hp5 (.inr rfl) he hz
  have hpieces (i : Idx p) := hf (i : ZMod p).val (idx_pos i) (ZMod.val_lt _)
  choose y hxy _ hdy using hpieces
  let e := algebraMap (𝓞 K) K
  have hez : e hz.toInteger = ζ := rfl
  have hbase (i : Idx p) : (X : K) - ζ ^ (i : ZMod p).val = e g * e (y i) := by
    simpa only [map_sub, map_natCast, map_pow, hez, map_mul] using congrArg e (hxy i)
  have hne (i : Idx p) : e g * e (y i) ≠ 0 := (hbase i) ▸ base_ne hx hz i
  refine ⟨y, e g, left_ne_zero_of_mul (hne 1), fun i => right_ne_zero_of_mul (hne i),
    hbase, prod_dvd_of_coprime ?_ (fun i _ => hdy i)⟩
  have hw := GeneralSplit.exponent_coprime (Fact.out : p.Prime) hp5 hl he
  have hd (i : Idx p) : y i ∣ (X : 𝓞 K) - hz.toInteger ^ (i : ZMod p).val := by
    rw [hxy]; exact dvd_mul_left _ _
  intro i _ j _ hij
  exact GeneralSplit.distinct_coprime Fact.out hz.toInteger_isPrimitiveRoot (ZMod.val_lt _)
    (ZMod.val_lt _) (idx_inj.ne hij) (hd i) (hd j)
    (hw.cast.pow_left.of_isCoprime_of_dvd_left (hdy i))

-- The full product of the pairwise coprime scaled factors divides W^l.
-- Adding l/2 to every exponent thus gives an integral l-th power.
private lemma integral_radical [Fact l.Prime] (hp5 : 5 ≤ p) (hl : Odd l) (hx : 2 ≤ X)
    (he : ∑ i ∈ range p, X ^ i = p * W ^ l) (hz : IsPrimitiveRoot ζ p)
    {e : code p l} (hu : u ^ l = rad X ζ (digit e)) :
    IsIntegral ℤ ((W : K) ^ (l / 2) * u) := by
  obtain ⟨y, g, hg, hy, hxy, a, ha⟩ := normalized_family hp5 Fact.out hx he hz
  let f := algebraMap (𝓞 K) K
  let n (i : Idx p) := ((↑(l / 2 : ℕ) : ℤ) + digit e i).toNat
  have hpow (i : Idx p) : f (y i) ^ (l / 2) * f (y i) ^ digit e i = f (y i) ^ n i := by
    have hn : 0 ≤ (↑(l / 2 : ℕ) : ℤ) + digit e i := by have := digit_half e i; omega
    rw [← zpow_natCast, ← zpow_add₀ (show f (y i) ≠ 0 from hy i), ← Int.toNat_of_nonneg hn,
      zpow_natCast]
  have hrad : u ^ l = ∏ i, f (y i) ^ digit e i := by
    rw [hu, rad]
    simp only [hxy, mul_zpow, prod_mul_distrib, degree_zero_prod hg _ (digit_sum hl e), one_mul]
    rfl
  have hw : (W : K) ^ l = (∏ i, f (y i)) * f a := by
    simpa only [map_pow, map_natCast, map_mul, map_prod] using congrArg f ha
  have heq : ((W : K) ^ (l / 2) * u) ^ l = f (a ^ (l / 2) * ∏ i, y i ^ n i) := by
    rw [mul_pow, pow_right_comm, hw, mul_pow, hrad, mul_comm _ (f a ^ _), mul_assoc,
      ← prod_pow, ← prod_mul_distrib, map_mul, map_pow, map_prod]
    simp only [hpow, map_pow]
  apply IsIntegral.of_pow (Fact.out : l.Prime).pos
  rw [heq]
  exact (a ^ (l / 2) * ∏ i, y i ^ n i).property

public lemma code_radicals [Fact l.Prime] (hp5 : 5 ≤ p) (hl : Odd l)
    (hlc : l.Coprime (2 * p)) (hx : 2 ≤ X) (he : ∑ i ∈ range p, X ^ i = p * W ^ l)
    (hz : IsPrimitiveRoot ζ p) :
    ∃ U : code p l → K, (∀ e, U e ^ l = rad X ζ (digit e)) ∧
      (∀ e, IsIntegral ℤ ((W : K) ^ (l / 2) * U e)) ∧
      (∀ (ψ : K →+* ℂ) e, ‖ψ (U e)‖ = 1) := by
  choose U hU using exists_radical hp5 hlc hx he hz
  refine ⟨U, hU, fun e => integral_radical hp5 hl hx he hz (hU e), ?_⟩
  intro ψ e
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fact.out : l.Prime).ne_zero).mp
  rw [← norm_pow, ← map_pow, hU, abs_rad hl hx hz, one_pow]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

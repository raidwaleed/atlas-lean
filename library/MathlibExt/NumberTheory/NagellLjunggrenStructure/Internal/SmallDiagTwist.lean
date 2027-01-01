/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField IsCyclotomicExtension Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
namespace SmallSplit

open GeneralSplit

variable {r X W c : ℕ} {L : Type*} [Field L] [NumberField L]
  [Fact r.Prime] [IsCyclotomicExtension {r} ℚ L] {ζ : L}

-- In the diagonal case we cannot absorb the torsion into an r-th power.
-- Instead take the 2r-th power, which kills both the unit and the ramified quotient.
private lemma remove_phase [IsCMField L] (hr5 : 5 ≤ r) (hz : IsPrimitiveRoot ζ r)
    {g : 𝓞 L} (hg : g = 1 ∨ g = hz.toInteger - 1) (u : (𝓞 L)ˣ) (n : ℕ) :
    (g ^ n * u) ^ (2 * r) = bar L (g ^ n * u) ^ (2 * r) := by
  obtain ⟨t, ht, hu⟩ := unit_quotient hr5 u
  have hu' : (u : 𝓞 L) ^ (2 * r) = bar L u ^ (2 * r) := by
    calc
      _ = (bar L u * t) ^ (2 * r) := congrArg (· ^ (2 * r)) hu
      _ = _ := by rw [mul_pow, ht, mul_one]
  have hg' : g ^ (2 * r) = bar L g ^ (2 * r) := by
    rcases hg with rfl | rfl
    · rw [map_one]
    let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
    have he : hz.toInteger - 1 = bar L (hz.toInteger - 1) * (-hz.toInteger) := by
      rw [map_sub, map_one]
      linear_combination root_bar φ hz.toInteger_isPrimitiveRoot (by omega)
    have hpow : (-hz.toInteger) ^ (2 * r) = 1 := by
      rw [pow_mul, neg_sq, pow_right_comm, hz.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
    exact (congrArg (· ^ (2 * r)) he).trans (by rw [mul_pow, hpow, mul_one])
  rw [map_mul, map_pow, mul_pow, mul_pow, pow_right_comm g, hg', pow_right_comm (bar L g) n, hu']

private lemma half_diagonal (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r)
    (he : ∑ i ∈ range r, X ^ i = c * W ^ r) (hz : IsPrimitiveRoot ζ r)
    (ab : ℕ × ℕ) (ha : 0 < ab.1) (hb : 0 < ab.2) (hab : ab.1 + ab.2 < r)
    (hcard : (halfSet r ab).card * 2 = r - 1) :
    ∃ v : L, v ^ (r * r) = ∏ i ∈ halfSet r ab, quotient X ζ i ^ (2 * r) := by
  have : IsCMField L := Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  have hroot := hz.toInteger_isPrimitiveRoot
  have hB := root_bar φ hroot (by omega)
  let s := halfSet r ab
  have hs : ∀ i ∈ s, 0 < i ∧ i < r ∧ CarryFree r ab.1 ab.2 i := by
    intro i hi
    obtain ⟨hir, hsel⟩ := mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hir
    exact ⟨hi1, hi2, _, _, of_decide_eq_true hsel⟩
  obtain ⟨g, J, u, hg, hprod⟩ := half_product hr5 hc Fact.out he hz (bar L) hB ha hb hab s hs hcard
  let e := algebraMap (𝓞 L) L
  let d : 𝓞 L := g ^ s.card * u
  have hphase : d ^ (2 * r) = bar L d ^ (2 * r) := remove_phase hr5 hz hg u s.card
  have hg0 : g ≠ 0 := hg.elim (fun h => by rw [h]; exact one_ne_zero)
    (fun h => by rw [h]; exact sub_ne_zero.mpr (hroot.ne_one (by omega)))
  have hd0 : e d ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    (mul_ne_zero (pow_ne_zero _ hg0) u.ne_zero)
  have hδ : e d ^ (2 * r) = e (bar L d) ^ (2 * r) := by rw [← map_pow, ← map_pow, hphase]
  have hez : e hz.toInteger = ζ := rfl
  have hbz : e (bar L hz.toInteger) = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [map_mul, map_one, hez] using congrArg e hB
  change (∏ i ∈ s, ((X : 𝓞 L) - hz.toInteger ^ i)) = d * J ^ r at hprod
  have hn : ∏ i ∈ s, ((X : L) - ζ ^ i) = e d * e J ^ r := by
    simpa only [map_prod, map_sub, map_natCast, map_pow, hez, map_mul] using congrArg e hprod
  have hden : ∏ i ∈ s, ((X : L) - (ζ ^ i)⁻¹) = e (bar L d) * e (bar L J) ^ r := by
    simpa only [map_prod, map_sub, map_natCast, map_pow, hbz, inv_pow, map_mul] using
      congrArg e (congrArg (bar L) hprod)
  refine ⟨(e J / e (bar L J)) ^ 2, ?_⟩
  unfold quotient
  rw [prod_pow, prod_div_distrib, hn, hden, div_pow _ _ (2 * r), mul_pow, mul_pow,
    ← hδ, mul_div_mul_left _ _ (pow_ne_zero _ hd0), ← div_pow, ← div_pow]
  rw [← pow_mul, ← pow_mul, mul_left_comm r 2]

private lemma twisted_one (hr : r ∈ [7, 11, 13, 17, 19, 23]) (hr5 : 5 ≤ r)
    (hx : 2 ≤ X) (hc : c = 1 ∨ c = r) (he : (X ^ r - 1) / (X - 1) = c * W ^ r)
    (hz : IsPrimitiveRoot ζ r) :
    ∃ (m : ℕ) (U : L), m < r ∧ U ^ r = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹)) := by
  let k := if r = 23 then 6 else 2
  obtain ⟨ps, hcheck⟩ := certificates hr
  rw [← Nat.geomSum_eq hx] at he
  have hrow : ∀ ab ∈ ps, ∃ v : L, v ^ (r * r) =
      ∏ i ∈ halfSet r ab, quotient X ζ i ^ (2 * r) := by
    intro ab hab
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨ha, hb, habr, hcard⟩ := hcheck.1 ab hab
    exact half_diagonal hr5 hc he hz ab ha hb habr hcard
  obtain ⟨v, hv⟩ := combine (fun i => quotient X ζ i ^ (2 * r)) ps hrow
  have hq : v ^ (r * r) = (quotient X ζ 1 ^ r) ^ (2 * k) := by
    calc
      _ = (∏ i ∈ Ico 1 r, quotient X ζ i ^ hits r ps i) ^ (2 * r) := by
        rw [hv, ← prod_pow]
        exact prod_congr rfl fun i _ => pow_right_comm _ _ _
      _ = _ := by
        rw [table_product hr5 hx hz hcheck]
        change (quotient X ζ 1 ^ k) ^ (2 * r) = _
        rw [← pow_mul, ← pow_mul, show k * (2 * r) = r * (2 * k) by ring]
  have hcop : (2 * k).Coprime (r * r) := by
    unfold k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨U, hU⟩ := extract (by positivity) hcop hq
  have hne : (X : L) - ζ ≠ 0 ∧ (X : L) - ζ⁻¹ ≠ 0 := by
    have aux (z : L) (h : IsPrimitiveRoot z r) : (X : L) - z ≠ 0 := by
      intro he
      have hpow := (congrArg (· ^ r) (sub_eq_zero.mp he)).trans h.pow_eq_one
      exact (Nat.one_lt_pow (by omega : r ≠ 0) hx).ne' (by exact_mod_cast hpow)
    exact ⟨aux ζ hz, aux _ hz.inv⟩
  have hneq : quotient X ζ 1 ≠ 0 := by
    rw [quotient, pow_one]
    exact div_ne_zero hne.1 hne.2
  have ht : (U ^ r / quotient X ζ 1) ^ r = 1 := by
    rw [div_pow, ← pow_mul, hU, div_self (pow_ne_zero _ hneq)]
  obtain ⟨m, hm, heq⟩ := hz.eq_pow_of_pow_eq_one ht
  have hh := ((eq_div_iff hneq).mp heq).symm
  rw [quotient, pow_one] at hh
  exact ⟨m, U, hm, hh⟩

end SmallSplit

-- Extract the twisted root and all the positive half of its conjugates.
public theorem small_twisted {r X W c : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23])
    (hx : 2 ≤ X) (hc : c = 1 ∨ c = r) (he : (X ^ r - 1) / (X - 1) = c * W ^ r)
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {r} ℚ L]
    {ζ : L} (hz : IsPrimitiveRoot ζ r) :
    ∃ (m : ℕ) (U : L) (u : Fin (r / 2) → L), m < r ∧
      U ^ r = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹)) ∧
      ∀ j, u j ^ r = ζ ^ (m * (j.val + 1)) *
        (((X : L) - ζ ^ (j.val + 1)) / ((X : L) - (ζ ^ (j.val + 1))⁻¹)) := by
  have hp : r.Prime ∧ 5 ≤ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have : Fact r.Prime := ⟨hp.1⟩
  obtain ⟨m, U, hm, hU⟩ := SmallSplit.twisted_one hr hp.2 hx hc he hz
  have hi := Polynomial.cyclotomic.irreducible_rat hp.1.pos
  let a (j : Fin (r / 2)) := ZMod.unitOfCoprime (j.val + 1)
    (Nat.coprime_of_lt_prime (by omega) (by omega) hp.1).symm
  let σ (j : Fin (r / 2)) := (autEquivPow L hi).symm (a j)
  refine ⟨m, U, fun j => σ j U, hm, hU, ?_⟩
  intro j
  have hσ : σ j ζ = ζ ^ (j.val + 1) := by
    rw [autEquivPow_apply_of_pow_eq_one L hi (σ j) hz.pow_eq_one]
    simp only [σ, MulEquiv.apply_symm_apply, a, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (by omega : j.val + 1 < r)]
  rw [← map_pow, hU, map_mul, map_pow, map_div₀, map_sub, map_sub, map_natCast,
    map_inv₀, hσ, ← pow_mul, mul_comm (j.val + 1)]

end MetaMathlibExt.NagellLjunggrenStructure.Internal

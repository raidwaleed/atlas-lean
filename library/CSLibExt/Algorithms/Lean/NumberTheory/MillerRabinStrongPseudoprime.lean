/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.MillerRabinErrorBound
public import MathlibExt.NumberTheory.StrongPseudoprime

/-!
# Miller–Rabin non-witnesses are strong liars

Two definitions of the same notion live in different parts of the library:

* `Cslib.Algorithms.Lean.MillerRabin.witness a n`, the procedure `WITNESS(a, n)`, which
  computes `a^u mod n` (with `n - 1 = 2^t u`, `u` odd) and squares it `t` times, reporting a
  witness when a nontrivial square root of `1` appears or the last value is not `1`;
* `MetaMathlibExt.IsStrongPseudoprime n b`: `n` is odd and composite and
  `b^u = 1` or `b^(2^i u) = -1` for some `i < t`.

`witness_eq_false_iff` characterises the non-witnesses by the congruences, and
`isStrongPseudoprime_iff_witness_eq_false` identifies the two notions for odd composite `n` and
every natural base `a` (no range restriction: both sides depend only on `a mod n`). Rabin's
theorem in the number-theoretic language follows (`card_isStrongPseudoprime_le_quarter`): an odd
composite `n` is a strong pseudoprime to at most `(n - 1)/4` of the bases `1, …, n - 1`.

The witness condition computed by `WITNESS` is the condition of the Proposition in the note added
on 10 May 1978 to Rabin, *Probabilistic algorithm for testing primality*, J. Number Theory 12
(1980), p. 137 (attributed there to Knuth), in the form its proof establishes.

## Relation to `CSLibExt.Algorithms.Lean.NumberTheory.MillerRabinErrorBound`

This module builds on that one: `card_isStrongPseudoprime_le_quarter` is its
`card_nonwitnesses_le_quarter` restated. The private lemmas `natCast_eq_one_iff'`,
`natCast_eq_neg_one_iff'` and `pow_two_pow_mod'` restate that module's lemmas of the same names
without the prime, which are private there and so cannot be used here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MillerRabin

open Cslib.Algorithms.Lean TimeM ModularExponentiation

/-- Uniqueness of the decomposition `m = 2^k d` with `d` odd. -/
private theorem two_pow_mul_odd_inj {k t d u : ℕ} (h : 2 ^ k * d = 2 ^ t * u) (hd : Odd d)
    (hu : Odd u) : k = t ∧ d = u := by
  have exponent_le {k t d u : ℕ} (h : 2 ^ k * d = 2 ^ t * u) (hu : Odd u) : k ≤ t :=
    (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).1
      ((Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hu)).dvd_of_dvd_mul_right ⟨d, h.symm⟩)
  obtain rfl := (exponent_le h hu).antisymm (exponent_le h.symm hd)
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

private theorem natCast_eq_one_iff' {n x : ℕ} (hn : 1 < n) : (x : ZMod n) = 1 ↔ x % n = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.2 (by omega)]

private theorem natCast_eq_neg_one_iff' {n x : ℕ} (hn : 1 < n) :
    (x : ZMod n) = -1 ↔ x % n = n - 1 := by
  have h : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← h, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show n - 1 < n by omega)]

private theorem pow_two_pow_mod' (n x i : ℕ) :
    (x * x % n) ^ (2 ^ i) % n = x ^ (2 ^ (i + 1)) % n := by
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']

private theorem sub_one_mul_sub_one_mod {n : ℕ} (hn : 2 ≤ n) : (n - 1) * (n - 1) % n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show (m + 1) * (m + 1) = (m + 2) * m + 1 by ring,
    Nat.mul_add_mod, Nat.one_mod_eq_one.2 (by omega)]

/-- **Converse for the squaring loop.** For `n > 2`, if the start `x < n` is `1`, or one of the
values `x^(2^i)` with `i < k` is `n - 1`, the loop reports no witness. Together with
`witnessLoop_eq_false_imp` this characterises the loop's *no witness* answer. -/
theorem witnessLoop_eq_false_of {n : ℕ} (hn : 2 < n) :
    ∀ k x, x < n → (x = 1 ∨ ∃ i < k, x ^ (2 ^ i) % n = n - 1) →
      (witnessLoop n k x).ret = false := by
  intro k
  induction k with
  | zero =>
      rintro x _ (rfl | ⟨i, hi, _⟩)
      · simp [witnessLoop]
      · omega
  | succ k ih =>
      intro x hx h
      have hone : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      obtain ⟨hc, hnext⟩ : ¬(x * x % n = 1 ∧ x ≠ 1 ∧ x ≠ n - 1) ∧
          (x * x % n = 1 ∨ ∃ i < k, (x * x % n) ^ (2 ^ i) % n = n - 1) := by
        rcases h with rfl | ⟨_ | j, hi, hxi⟩
        · simp [hone]
        · obtain rfl : x = n - 1 := by rwa [pow_zero, pow_one, Nat.mod_eq_of_lt hx] at hxi
          exact ⟨fun hc => hc.2.2 rfl, .inl (sub_one_mul_sub_one_mod (by omega))⟩
        · rw [← pow_two_pow_mod'] at hxi
          refine ⟨fun hc => ?_, .inr ⟨j, by omega, hxi⟩⟩
          rw [hc.1, one_pow, hone] at hxi
          omega
      simp only [witnessLoop, ret_bind, hc, ite_false]
      exact ih _ (Nat.mod_lt _ (by omega)) hnext

/-- **The Miller–Rabin non-witnesses, by congruences.** For `n > 2`, with `n - 1 = 2^t u` and `u`
odd (`twoAdicSplit`), `WITNESS(a, n)` reports no witness if and only if `a^u ≡ 1 (mod n)` or
`a^(2^i u) ≡ -1 (mod n)` for some `i < t`. In the notation of Rabin (J. Number Theory 12
(1980), note added 10 May 1978, p. 137: `x₀ = a^u mod n`, `xᵢ = x_{i-1}² mod n`), these are the
bases for which the squaring chain reaches `1` either from the start or through `n - 1`. -/
theorem witness_eq_false_iff {n a : ℕ} (hn : 2 < n) :
    (witness a n).ret = false ↔
      (a ^ (twoAdicSplit (n - 1)).2 % n = 1 ∨
        ∃ i < (twoAdicSplit (n - 1)).1, a ^ (2 ^ i * (twoAdicSplit (n - 1)).2) % n = n - 1) := by
  refine ⟨witness_eq_false_imp (by omega), fun h => ?_⟩
  obtain ⟨_, hodd⟩ := twoAdicSplit_spec (n - 1) (by omega)
  simp only [witness, ret_bind]
  rw [modularExponentiation_correct a _ n (by omega)]
  refine witnessLoop_eq_false_of hn _ _ (Nat.mod_lt _ (by omega)) ?_
  simpa only [← Nat.pow_mod, ← pow_mul, Nat.mul_comm] using h

/-- **Miller–Rabin non-witnesses are exactly the bases to which `n` is a strong pseudoprime.**
For an odd composite `n` and every natural `a`, `n` is a strong pseudoprime to the base
`a mod n` (`MetaMathlibExt.IsStrongPseudoprime`) if and only if the library's `witness a n`
(the procedure `WITNESS` of the Miller–Rabin test) reports no witness. This bridges the
number-theoretic and the algorithmic definitions; both sides depend only on `a mod n`. -/
theorem isStrongPseudoprime_iff_witness_eq_false {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hodd : Odd n) (a : ℕ) :
    MetaMathlibExt.IsStrongPseudoprime n (a : ZMod n) ↔ (witness a n).ret = false := by
  have hn2 : 2 < n := lt_of_le_of_ne hn (by rintro rfl; exact absurd hodd (by decide))
  obtain ⟨hsplit, hu⟩ := twoAdicSplit_spec (n - 1) (by omega)
  rw [witness_eq_false_iff hn2, MetaMathlibExt.isStrongPseudoprime_iff]
  simp only [← Nat.cast_pow, natCast_eq_one_iff' hn, natCast_eq_neg_one_iff' hn]
  constructor
  · rintro ⟨-, -, -, k, d, hkd, hd, h⟩
    obtain ⟨rfl, rfl⟩ := two_pow_mul_odd_inj (hkd.symm.trans hsplit) hd (Nat.odd_iff.2 hu)
    exact h
  · exact fun h => ⟨hn, hcomp, hodd, _, _, hsplit, Nat.odd_iff.2 hu, h⟩

open Classical in
/-- **Rabin's `1/4` bound for strong pseudoprimes.** An odd composite `n` is a strong pseudoprime
(`MetaMathlibExt.IsStrongPseudoprime`) to at most `(n - 1)/4` of the bases `1, …, n - 1`.
This is the Proposition in the note added on 10 May 1978 to Rabin, *Probabilistic algorithm for
testing primality*, J. Number Theory 12 (1980), p. 137 (for odd composite `n > 4`, at least
`3(n - 1)/4` of the `1 ≤ x < n` are witnesses), deduced from his Theorem 1 (p. 130); the bound was
proved independently by Monier (1980; attribution taken from secondary sources). It is the
number-theoretic form of `card_nonwitnesses_le_quarter`. -/
theorem card_isStrongPseudoprime_le_quarter {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hodd : Odd n) :
    ((Finset.Ioo 0 n).filter fun a : ℕ => MetaMathlibExt.IsStrongPseudoprime n (a : ZMod n)).card ≤
      (n - 1) / 4 := by
  have h : ((Finset.Ioo 0 n).filter fun a : ℕ =>
      MetaMathlibExt.IsStrongPseudoprime n (a : ZMod n)) = nonwitnesses n := by
    unfold nonwitnesses
    exact Finset.filter_congr fun a _ =>
      isStrongPseudoprime_iff_witness_eq_false hn hcomp hodd a
  rw [h]
  exact card_nonwitnesses_le_quarter hn (Nat.odd_iff.1 hodd) hcomp

end Cslib.Algorithms.Lean.MillerRabin

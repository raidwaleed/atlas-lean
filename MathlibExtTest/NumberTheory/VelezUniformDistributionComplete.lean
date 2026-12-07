/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionComplete
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.VelezUniformDistributionCompleteTest

/-- Helper recurrence `w (n + 2) = 2 * w (n + 1) - w n` with `w 0 = 0, w 1 = 1` (so `w n = n`),
having `a = 2, b = -1, D = 0`. -/
private def linSeq : ℕ → ℤ := fun n => (n : ℤ)

private lemma linSeq_rec (n : ℕ) : linSeq (n + 2) = 2 * linSeq (n + 1) + (-1) * linSeq n := by
  dsimp [linSeq]; ring

private lemma linSeq_reg (p : ℕ) [Fact p.Prime] : IsRegularMod linSeq p := by
  dsimp [IsRegularMod, linSeq]
  intro hd
  have h1 : (p : ℤ) ∣ 1 := by simpa using hd
  have hp : p.Prime := Fact.out
  exact hp.not_dvd_one (by exact_mod_cast h1)

/-- Helper recurrence `w (n + 2) = 2 * w (n + 1) + 3 * w n` with `w 0 = 0, w 1 = 1`
(`a = 2 ≡ 2 (mod 4)`, `b = 3 ≡ 3 (mod 4)`, `D = 16`). -/
private def seq23 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * seq23 (n + 1) + 3 * seq23 n

private lemma seq23_rec (n : ℕ) : seq23 (n + 2) = 2 * seq23 (n + 1) + 3 * seq23 n := rfl

-- Positive test for `recurrencePeriodMod_const` and `recurrenceRestrictedPeriodMod_const`.
example : recurrencePeriodMod (fun _ => (5 : ℤ)) 7 = 1 ∧
    recurrenceRestrictedPeriodMod (fun _ => (5 : ℤ)) 7 = 1 :=
  ⟨recurrencePeriodMod_const 5 7, recurrenceRestrictedPeriodMod_const 5 7⟩

-- Positive test for `not_isRegularMod_two_iff`.
example : ¬ IsRegularMod (fun _ : ℕ => (1 : ℤ)) 2 ∧
    (2 : ℤ) ∣ (0 : ℤ) ^ 2 + 4 * 1 := by
  have h := not_isRegularMod_two_iff (a := 0) (b := 1) (w := fun _ => (1 : ℤ))
    (fun _ => by ring) (by norm_num) (by norm_num)
  have hirr : ¬ IsRegularMod (fun _ : ℕ => (1 : ℤ)) 2 := h.1.mpr (by norm_num)
  exact ⟨hirr, (h.2 hirr).1⟩

-- Positive test for `recurrencePeriodMod_eq_of_isRegularMod`.
example : recurrencePeriodMod linSeq (5 ^ 2) = recurrencePeriodMod (fun n => (n : ℤ) + 1) (5 ^ 2) ∧
    recurrenceRestrictedPeriodMod linSeq (5 ^ 2) =
      recurrenceRestrictedPeriodMod (fun n => (n : ℤ) + 1) (5 ^ 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrec' : ∀ n : ℕ, ((n + 2 : ℕ) : ℤ) + 1 =
      2 * (((n + 1 : ℕ) : ℤ) + 1) + (-1) * ((n : ℤ) + 1) := by
    intro n; push_cast; ring
  have hreg' : IsRegularMod (fun n : ℕ => (n : ℤ) + 1) 5 := by
    dsimp [IsRegularMod]; norm_num
  exact recurrencePeriodMod_eq_of_isRegularMod linSeq_rec hrec' (p := 5) (e := 2)
    (by norm_num) (by norm_num) (linSeq_reg 5) hreg'

-- Positive test for `uniformlyDistributedMod_prime_iff` (`p = 5`).
example : IsUniformlyDistributedMod linSeq 5 ∧ recurrenceRestrictedPeriodMod linSeq 5 = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := uniformlyDistributedMod_prime_iff linSeq_rec (p := 5) (by norm_num)
  have hud : IsUniformlyDistributedMod linSeq 5 :=
    h.1.mpr ⟨by norm_num, linSeq_reg 5⟩
  exact ⟨hud, (h.2 hud).1⟩

-- Positive test for `uniformlyDistributedMod_prime_pow_iff_of_five_le` (`p = 5, e = 2`).
example : IsUniformlyDistributedMod linSeq (5 ^ 2) ∧
    recurrenceRestrictedPeriodMod linSeq (5 ^ 2) = 5 ^ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := uniformlyDistributedMod_prime_pow_iff_of_five_le linSeq_rec (p := 5) (e := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hud : IsUniformlyDistributedMod linSeq (5 ^ 2) :=
    h.1.mpr ⟨by norm_num, linSeq_reg 5⟩
  exact ⟨hud, (h.2 hud).2.1⟩

-- Positive test for `uniformlyDistributedMod_three_pow_iff` (`e = 2`).
example : IsUniformlyDistributedMod linSeq (3 ^ 2) ∧
    recurrenceRestrictedPeriodMod linSeq (3 ^ 2) = 3 ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := uniformlyDistributedMod_three_pow_iff linSeq_rec (e := 2) (by norm_num) (by norm_num)
  have hud : IsUniformlyDistributedMod linSeq (3 ^ 2) :=
    h.1.mpr ⟨by norm_num, by decide, linSeq_reg 3⟩
  exact ⟨hud, (h.2 hud).2.1⟩

-- Positive test for `uniformlyDistributedMod_two_pow_iff` (`e = 2`).
example : IsUniformlyDistributedMod seq23 (2 ^ 2) ∧
    recurrencePeriodMod seq23 (2 ^ 2) = 2 ^ 2 := by
  have h := uniformlyDistributedMod_two_pow_iff seq23_rec (e := 2) (by norm_num) (by norm_num)
  have hreg : IsRegularMod seq23 2 := by
    dsimp [IsRegularMod, seq23]; norm_num
  have hud : IsUniformlyDistributedMod seq23 (2 ^ 2) :=
    h.1.mpr ⟨by norm_num, by decide, by decide, by decide, hreg⟩
  exact ⟨hud, (h.2 hud).2.2⟩

-- Positive test for `bumby_uniformlyDistributed_arithmeticProgression` (`p = 5`).
example : ∃ A B : ℤ, ¬ (5 : ℤ) ∣ B ∧ ∀ i < 5, linSeq (3 + i * 2) ≡ A + i * B [ZMOD 5] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := uniformlyDistributedMod_prime_iff linSeq_rec (p := 5) (by norm_num)
  have hud : IsUniformlyDistributedMod linSeq 5 := h.1.mpr ⟨by norm_num, linSeq_reg 5⟩
  have hE : recurrencePeriodMod linSeq 5 / 5 = 1 := by
    have hord := ((h.2 hud).2.1 (by norm_num)).2
    have hval : ((2 : ℤ) : ZMod 5) * (2 : ZMod 5)⁻¹ = 1 := by
      have h2ne : (2 : ZMod 5) ≠ 0 := by
        intro h0; have := (ZMod.natCast_eq_zero_iff 2 5).mp h0; omega
      norm_cast; exact mul_inv_cancel₀ h2ne
    rw [hord, hval, orderOf_one]
  exact bumby_uniformlyDistributed_arithmeticProgression linSeq_rec (p := 5) (by norm_num) hud
    (by rw [hE]; exact one_dvd 2) (by decide) 3

-- Positive test for `velez_uniformlyDistributed_subsequence` (`p = 5, e = 2`).
example : ∀ x : ℤ,
    residueCount (fun n => linSeq (4 + n * (recurrencePeriodMod linSeq (5 ^ 2) / 5 ^ 2)))
      (5 ^ 2) (5 ^ 2) x = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := uniformlyDistributedMod_prime_pow_iff_of_five_le linSeq_rec (p := 5) (e := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hud : IsUniformlyDistributedMod linSeq (5 ^ 2) := h.1.mpr ⟨by norm_num, linSeq_reg 5⟩
  exact (velez_uniformlyDistributed_subsequence linSeq_rec (p := 5) (e := 2)
    (by norm_num) (by norm_num) hud 4).1

-- Positive test for `uniformlyDistributed_subsequence_residueCount` (`p = 5, e = 2, g = 3`).
example : ∀ x : ℤ,
    let E := recurrencePeriodMod linSeq (5 ^ 2) / 5 ^ 2
    let r := E / Nat.gcd 3 E
    residueCount (fun n => linSeq (2 + n * 3)) (5 ^ 2) (5 ^ 2 * r) x = r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := uniformlyDistributedMod_prime_pow_iff_of_five_le linSeq_rec (p := 5) (e := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hud : IsUniformlyDistributedMod linSeq (5 ^ 2) := h.1.mpr ⟨by norm_num, linSeq_reg 5⟩
  exact (uniformlyDistributed_subsequence_residueCount linSeq_rec (p := 5) (e := 2)
    (by norm_num) (by norm_num) hud (g := 3) (by norm_num) (by decide) 2).1

-- Negative boundary test for `uniformlyDistributedMod_three_pow_iff`:
-- for `a = 1, b = -1` (`w 0 = 0, w 1 = 1`), all other hypotheses hold (`3 ∤ b`, `3 ∣ D = -3`,
-- `w` is `3`-regular), but `D = -3 ≡ 6 (mod 9)` violates `¬ D ≡ 6 [ZMOD 9]`, and indeed `w` is
-- not uniformly distributed modulo `3 ^ 2 = 9`.
private def bad3Seq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 1 * bad3Seq (n + 1) + (-1) * bad3Seq n

example : ¬ IsUniformlyDistributedMod bad3Seq (3 ^ 2) := by
  have h := (uniformlyDistributedMod_three_pow_iff (a := 1) (b := -1) (w := bad3Seq)
    (fun _ => rfl) (e := 2) (by norm_num) (by norm_num)).1
  rw [h]
  rintro ⟨_, hne6, _⟩
  exact hne6 (by decide)

end MetaMathlibExt.VelezUniformDistributionCompleteTest

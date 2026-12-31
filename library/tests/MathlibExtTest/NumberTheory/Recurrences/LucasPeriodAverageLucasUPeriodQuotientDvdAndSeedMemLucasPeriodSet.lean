/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodQuotientDvdAndSeedMemLucasPeriodSet

/-!
# Lucas period quotients and returns at seed indices
-/

open MetaMathlibExt

variable (a : LucasSequenceParams) (hnd : IsNondegenerateLucasPair a.p a.q)

include hnd

example (hq : a.q = -1) (p : ℕ) (hp : p.Prime) (hc : ¬ (p : ℤ) ∣ a.q) :
    lucasUPeriod a p ∣ 4 * lucasURestrictedPeriod a p := by
  obtain ⟨hd, h, -⟩ :=
    (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inl hq)).1 p hp hc
  simpa only [Nat.div_mul_cancel hd] using
    mul_dvd_mul (h hq) (dvd_refl (lucasURestrictedPeriod a p))

example (hq : a.q = 1) (p : ℕ) (hp : p.Prime) (hc : ¬ (p : ℤ) ∣ a.q) :
    lucasUPeriod a p ∣ 2 * lucasURestrictedPeriod a p := by
  obtain ⟨hd, -, h⟩ :=
    (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inr (.inl hq))).1 p hp hc
  simpa only [Nat.div_mul_cancel hd] using
    mul_dvd_mul (h (by omega)) (dvd_refl (lucasURestrictedPeriod a p))

example (hq : a.q = -1) (hp : a.p ≡ 3 [ZMOD 6]) :
    lucasUPeriod a 1 ∣ 1 ∧ (6 : ℤ) ∣ lucasU a 6 := by
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inl hq)).2
  exact ⟨(h 1 (.inl rfl)).2.2, ((lucasUPeriod_dvd_iff a 6 6).mp
    (h 6 (.inr (.inl ⟨.inl ⟨hp, hq⟩, rfl⟩))).2.2).1⟩

example (hq : a.q = 1) (hp : a.p ≡ 1 [ZMOD 6] ∨ a.p ≡ -1 [ZMOD 6]) :
    (6 : ℤ) ∣ lucasU a 7 - 1 := by
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inr (.inl hq))).2
  exact ((lucasUPeriod_dvd_iff a 6 6).mp (h 6 (.inr (.inl ⟨.inr ⟨hp, hq⟩, rfl⟩))).2.2).2

example (hq : a.q = -1) (hp : a.p ≡ 1 [ZMOD 6] ∨ a.p ≡ -1 [ZMOD 6]) :
    (24 : ℤ) ∣ lucasU a 24 := by
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inl hq)).2
  exact ((lucasUPeriod_dvd_iff a 24 24).mp (h 24 (.inr (.inr (.inl ⟨hp, hq, rfl⟩)))).2.2).1

example (hq : a.q = 1) (hp : a.p ≡ 3 [ZMOD 6]) : (12 : ℤ) ∣ lucasU a 13 - 1 := by
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inr (.inl hq))).2
  exact ((lucasUPeriod_dvd_iff a 12 12).mp
    (h 12 (.inr (.inr (.inr (.inl ⟨hp, hq, rfl⟩))))).2.2).2

example (ho : Odd a.q) (hp : a.p = -a.q - 1) (hn : a.q ≠ -1)
    (p : ℕ) (hprime : p.Prime) (hc : ¬ (p : ℤ) ∣ a.q) :
    lucasUPeriod a 2 ∣ 2 ∧ lucasUPeriod a p / lucasURestrictedPeriod a p ∣ 2 := by
  have h := lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet a hnd (.inr (.inr ⟨ho, hp⟩))
  exact ⟨(h.2 2 (.inr (.inr (.inr (.inr ⟨ho, hp, rfl⟩))))).2.2, (h.1 p hprime hc).2.2 hn⟩

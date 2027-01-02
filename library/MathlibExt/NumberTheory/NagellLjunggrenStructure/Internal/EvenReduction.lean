/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Int.Basic
import MathlibExt.NumberTheory.NagellLjunggrenSolutions

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The second factor is congruent to two modulo the first, and the first is odd.
private theorem even_factors_coprime {x m : ℕ} (hx : 2 ≤ x) (hm : Odd m) :
    Nat.Coprime (∑ i ∈ range m, x ^ i) (x ^ m + 1) := by
  have hx1 : 1 ≤ x := by omega
  have h := geom_sum_mul_add (x - 1) m
  rw [Nat.sub_add_cancel hx1] at h
  rw [← h, add_assoc, one_add_one_eq_two, Nat.coprime_mul_left_add_right,
    Nat.coprime_two_right, Nat.odd_iff]
  have hmod : (∑ i ∈ range m, x ^ i) ≡ ∑ i ∈ range m, (x % 2) ^ i [MOD 2] :=
    Nat.ModEq.sum fun i _ => (Nat.mod_modEq x 2).symm.pow i
  unfold Nat.ModEq at hmod
  refine hmod.trans ?_
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    simp [he, zero_geom_sum, hm0]
  · simpa [ho] using Nat.odd_iff.mp hm

private theorem even_factors {x m : ℕ} (hx : 2 ≤ x) :
    (x ^ (2 * m) - 1) / (x - 1) = (∑ i ∈ range m, x ^ i) * (x ^ m + 1) := by
  rw [← Nat.geomSum_eq hx, two_mul, sum_range_add, mul_add, mul_one, add_comm, mul_comm]
  simp only [pow_add, mul_sum]

public theorem even_reduction {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (h3 : ¬3 ∣ n) (h4 : ¬4 ∣ n) (h5 : ¬5 ∣ n) (h2 : 2 ∣ n) :
    ∃ m u v : ℕ, n = 2 * m ∧ 7 ≤ m ∧ Odd m ∧ 2 ≤ u ∧ 2 ≤ v ∧
      (x ^ m - 1) / (x - 1) = u ^ l ∧ x ^ m + 1 = v ^ l ∧ 5 ≤ l := by
  have hl5 : 5 ≤ l := by
    have hlodd := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
    by_contra! hn5
    have he := nagell_ljunggren_solutions x y n l hx hy hn hl.two_le h
      (.inr (.inr (.inr ⟨by omega, by omega⟩)))
    simp only [Prod.mk.injEq] at he
    omega
  obtain ⟨m, rfl⟩ := h2
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hm : 7 ≤ m := by
    have hne3 : m ≠ 3 := by rintro rfl; exact h3 (by decide)
    have hne5 : m ≠ 5 := by rintro rfl; exact h5 (by decide)
    have := Nat.odd_iff.mp ho
    omega
  have hc := even_factors_coprime hx ho
  rw [even_factors hx] at h
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) h
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm)
    ((mul_comm _ _).trans h)
  refine ⟨m, u, v, rfl, hm, ho, ?_, ?_, (Nat.geomSum_eq hx m).symm.trans hu, hv, hl5⟩
  · have hlt : 1 < ∑ i ∈ range m, x ^ i := by
      calc
        1 < x ^ 1 := by rw [pow_one]; omega
        _ ≤ _ := single_le_sum (fun i _ => Nat.zero_le (x ^ i)) (mem_range.mpr (by omega))
    rw [hu] at hlt
    exact lt_of_not_ge fun hle => hlt.not_ge (pow_le_one₀ (Nat.zero_le _) hle)
  · have hlt : 1 < v ^ l := by rw [← hv]; exact Nat.succ_lt_succ (by positivity)
    exact lt_of_not_ge fun hle => hlt.not_ge (pow_le_one₀ (Nat.zero_le _) hle)

end MetaMathlibExt.NagellLjunggrenStructure.Internal

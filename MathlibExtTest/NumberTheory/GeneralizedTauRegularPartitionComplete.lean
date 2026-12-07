/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionComplete

namespace MetaMathlibExt

-- Positive nonzero tests for `generalizedTau_fourteen_six_odd_index_mod_two`:
-- At `n = 1` (triangular, `1 = 1*2/2`), `τ_6(3)` is odd and `τ_{14}(3) ≡ R_8(1) = 1 [ZMOD 2]`.
example : Odd (generalizedTau 6 3) :=
  (generalizedTau_fourteen_six_odd_index_mod_two 1 one_pos).2.mpr ⟨1, rfl⟩

example : generalizedTau 14 3 ≡ 1 [ZMOD 2] := by
  have h := (generalizedTau_fourteen_six_odd_index_mod_two 1 one_pos).1
  have hcard : (Nat.Partition.restricted 1 (¬ 8 ∣ ·)).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨Nat.Partition.indiscrete 1, ?_⟩
    ext p
    simp only [Finset.mem_singleton, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro _
      ext
      have hp : p.parts.sum = 1 := p.parts_sum
      have hpos : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
      have hle : p.parts.card ≤ 1 := by
        have h1 : (p.parts.map fun _ => 1).sum ≤ p.parts.sum :=
          Multiset.sum_map_le_sum (s := p.parts) (f := fun _ => 1) hpos
        simpa [hp] using h1
      have hge : 1 ≤ p.parts.card := by
        by_contra h0
        have hemp : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [hemp] at hp
        simp at hp
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (by omega : p.parts.card = 1)
      rw [hx] at hp ⊢
      simp only [Multiset.sum_singleton] at hp
      subst hp
      rfl
    · rintro rfl
      intro x hx
      have hx1 : x = 1 := by simpa [Nat.Partition.indiscrete] using hx
      subst hx1
      decide
  simpa [hcard] using h

-- At `n = 2` (not triangular), `τ_6(5)` is not odd.
example : ¬ Odd (generalizedTau 6 5) := by
  rw [(generalizedTau_fourteen_six_odd_index_mod_two 2 two_pos).2]
  rintro ⟨m, hm⟩
  have hlt : m < 3 := by
    by_contra hge
    have : 3 ≤ m := by omega
    have : 12 ≤ m * (m + 1) := by nlinarith
    omega
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> norm_num at hm

-- At `n = 3` (triangular, `3 = 2 * 3 / 2`), `τ_6(7)` is odd.
example : Odd (generalizedTau 6 7) :=
  (generalizedTau_fourteen_six_odd_index_mod_two 3 (by decide)).2.mpr ⟨2, rfl⟩

-- Positive nonzero tests for `card_nine_regular_modEq_sigma`:
-- At `n = 1`, `R_9(1) ≡ σ(4) = 7 ≡ 1 [ZMOD 3]`.
example : ((Nat.Partition.restricted 1 (¬ 9 ∣ ·)).card : ℤ) ≡ 1 [ZMOD 3] := by
  have h := card_nine_regular_modEq_sigma 1 one_pos
  have hs : (ArithmeticFunction.sigma 1 4 : ℤ) = 7 := by decide
  rw [show 3 * 1 + 1 = 4 by decide, hs] at h
  exact h.trans (by decide : (7 : ℤ) ≡ 1 [ZMOD 3])

-- At `n = 2`, `R_9(2) ≡ σ(7) = 8 ≡ 2 [ZMOD 3]`.
example : ((Nat.Partition.restricted 2 (¬ 9 ∣ ·)).card : ℤ) ≡ 2 [ZMOD 3] := by
  have h := card_nine_regular_modEq_sigma 2 two_pos
  have hs : (ArithmeticFunction.sigma 1 7 : ℤ) = 8 := by decide
  rw [show 3 * 2 + 1 = 7 by decide, hs] at h
  exact h.trans (by decide : (8 : ℤ) ≡ 2 [ZMOD 3])

-- Positive nonzero tests for `ramanujanTau_modEq_divisors_twentyfour`:
-- Check all five congruences at `m = 0` and the `r = 6` congruence at `m = 1`.
example : generalizedTau 24 2 ≡ 0 [ZMOD 24] ∧
    generalizedTau 24 5 ≡ 0 [ZMOD 6] ∧
    generalizedTau 24 7 ≡ 0 [ZMOD 8] ∧
    generalizedTau 24 9 ≡ 0 [ZMOD 3] ∧
    generalizedTau 24 13 ≡ 0 [ZMOD 2] ∧
    generalizedTau 24 31 ≡ 0 [ZMOD 8] := by
  have h0 := ramanujanTau_modEq_divisors_twentyfour 0
  have h1 := ramanujanTau_modEq_divisors_twentyfour 1
  exact ⟨h0.1 1 (by decide), h0.2.1 4 (by decide), h0.2.2.1 6 (by decide),
    h0.2.2.2.1 8 (by decide), h0.2.2.2.2, h1.2.2.1 6 (by decide)⟩

-- Negative boundary test for `ramanujanTau_modEq_divisors_twentyfour`:
-- Taking `r = 0` (outside all five residue sets) fails even modulo `2`, since `τ(1) = 1`.
example : ¬ (generalizedTau 24 (24 * 0 + 0 + 1) ≡ 0 [ZMOD 2]) := by
  rw [show 24 * 0 + 0 + 1 = 1 by decide, generalizedTau_one]
  decide

end MetaMathlibExt

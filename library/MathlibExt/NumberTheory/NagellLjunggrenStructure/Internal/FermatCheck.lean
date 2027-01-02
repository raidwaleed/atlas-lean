/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.FermatCheck

-- At an auxiliary prime t congruent to 1 modulo l, an l-th power raised to
-- the exponent (t-1)/l has residue either zero or one.
@[expose] public def rejects (l n t : ℕ) : Bool :=
  1 < (n % t) ^ ((t - 1) / l) % t

@[expose] public def check (r l c X : ℕ) (ts : List ℕ) : Bool :=
  let n := (X ^ r - 1) / (X - 1)
  n % c != 0 || ts.any (rejects l (n / c))

public theorem not_checked {X W c r l : ℕ} (hc : 0 < c) (ts : List ℕ)
    (ht : ∀ t ∈ ts, Nat.Prime t ∧ l ∣ t - 1)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) : check r l c X ts ≠ true := by
  intro h
  simp only [check, he, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hc, bne_self_eq_false,
    Bool.false_or, List.any_eq_true] at h
  obtain ⟨t, hmem, hrej⟩ := h
  obtain ⟨hp, hd⟩ := ht t hmem
  have ht1 := hp.one_lt
  unfold rejects at hrej
  rw [decide_eq_true_eq, ← Nat.pow_mod, ← pow_mul, Nat.mul_div_cancel' hd] at hrej
  by_cases h : t ∣ W
  · have := Nat.mod_eq_zero_of_dvd (dvd_pow h (by omega : t - 1 ≠ 0))
    omega
  · have hm := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h).symm
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt ht1] at hm
    omega

end MetaMathlibExt.NagellLjunggrenStructure.Internal.FermatCheck

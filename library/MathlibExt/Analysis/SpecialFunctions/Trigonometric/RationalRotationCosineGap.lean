/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Cosine gap for rational rotations

`MathlibExt.rational_rotation_cosine_gap` gives the largest absolute cosine away from multiples
of the denominator and identifies the two residues that attain it.
-/

open Real

namespace MathlibExt

/-- **Cosine gap for a coprime numerator.** Let `p`, `q`, `m` be natural numbers with `1 < q`
and `p` coprime to `q`. The absolute cosine of `m * (p * π / q)` is one if `q ∣ m`. Otherwise
it is at most `cos (π / q)`, with equality exactly when `m * p` is congruent to `1` or `q - 1`
modulo `q`. This allows `m = 0` and does not require `p < q`. -/
public theorem rational_rotation_cosine_gap_of_coprime (p q m : ℕ) (hq : 1 < q)
    (hcop : Nat.Coprime p q) :
    let a := |cos ((m : ℝ) * (p * π / q))|
    (q ∣ m → a = 1) ∧ (¬q ∣ m → a ≤ cos (π / q) ∧
      (a = cos (π / q) ↔ m * p ≡ 1 [MOD q] ∨ m * p ≡ q - 1 [MOD q])) := by
  let x := π / q
  let r := m * p % q
  have hx : 0 < x := by unfold x; positivity
  have hqx : (q : ℝ) * x = π := mul_div_cancel₀ π (by positivity)
  have hr : r < q := Nat.mod_lt _ (by omega)
  have hzero : r = 0 ↔ q ∣ m := Nat.dvd_iff_mod_eq_zero.symm.trans hcop.symm.dvd_mul_right
  -- Remove the whole multiples of π before measuring the distance to the nearer endpoint.
  have he : (m : ℝ) * (p * π / q) = r * x + ↑(m * p / q) * π := by
    calc
      _ = ((m * p : ℕ) : ℝ) * x := by unfold x; push_cast; ring
      _ = ((r + q * (m * p / q) : ℕ) : ℝ) * x := by unfold r; rw [Nat.mod_add_div]
      _ = _ := by push_cast; rw [add_mul, mul_comm (q : ℝ), mul_assoc, hqx]
  dsimp only
  rw [he, cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine ⟨fun h ↦ by simp [hzero.mpr h], fun h ↦ ?_⟩
  have hr₀ : r ≠ 0 := mt hzero.mp h
  let d := min r (q - r)
  have hd : 1 ≤ d := by omega
  have hdx : (d : ℝ) * x ≤ π / 2 := by
    have hsum : (d : ℝ) + d ≤ q := by exact_mod_cast (show d + d ≤ q by omega)
    have hle := mul_le_mul_of_nonneg_right hsum hx.le
    rw [add_mul, hqx] at hle
    linarith
  have hfold : |cos (r * x)| = cos (d * x) := by
    have hd₀ : 0 ≤ (d : ℝ) * x := by positivity
    have hpos := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans hd₀, hdx⟩
    rw [← abs_of_nonneg hpos]
    unfold d
    rcases le_total r (q - r) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, Nat.cast_sub hr.le, sub_mul, hqx, cos_pi_sub, abs_neg]
  have hle : x ≤ d * x := le_mul_of_one_le_left hx.le (by exact_mod_cast hd)
  have hdm : (d : ℝ) * x ∈ Set.Icc (0 : ℝ) π := ⟨hx.le.trans hle, by linarith [pi_pos]⟩
  have hxm : x ∈ Set.Icc (0 : ℝ) π := ⟨hx.le, hle.trans hdm.2⟩
  rw [hfold]
  refine ⟨strictAntiOn_cos.antitoneOn hxm hdm hle, ?_⟩
  have heq : cos (d * x) = cos x ↔ d = 1 := by
    constructor
    · intro hc
      have he' := strictAntiOn_cos.injOn hdm hxm hc
      exact_mod_cast mul_right_cancel₀ hx.ne' (he'.trans (one_mul x).symm)
    · rintro hd₁
      simp [hd₁]
  change cos (d * x) = cos x ↔ _
  rw [heq, Nat.ModEq, Nat.ModEq, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (show q - 1 < q by omega)]
  change d = 1 ↔ r = 1 ∨ r = q - 1
  omega

/-- **Cosine gap for rational rotations.** For coprime integers `1 ≤ p < q` and a positive
integer `m`, set `θ = p * π / q`. If `q ∣ m` then `|cos (m * θ)| = 1`. Otherwise
`|cos (m * θ)| ≤ cos (π / q)`, with equality precisely for `m * p ≡ ±1` modulo `q`.
The two representatives `1` and `q - 1` coincide when `q = 2`. Positivity of `m` specifies
the rotation count but is not needed by `rational_rotation_cosine_gap_of_coprime`. -/
public theorem rational_rotation_cosine_gap (p q m : ℕ) (hp : 1 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime p q) (_hm : 0 < m) :
    let a := |cos ((m : ℝ) * (p * π / q))|
    (q ∣ m → a = 1) ∧ (¬q ∣ m → a ≤ cos (π / q) ∧
      (a = cos (π / q) ↔ m * p ≡ 1 [MOD q] ∨ m * p ≡ q - 1 [MOD q])) :=
  rational_rotation_cosine_gap_of_coprime p q m (hp.trans_lt hpq) hcop

end MathlibExt

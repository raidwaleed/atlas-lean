/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.PhaseBuckets
public import MathlibExt.NumberTheory.DenseEgyptian.CofactorMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residue coverage by four-prime cofactors below the modulus

A coarse four-divisor estimate, with no iterated logarithm, suffices here: the
available cofactor set is large compared with both `(log n)^4` and
`B^(2/3) (log n)^3`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

private theorem enough_energy {n : ℕ} [NeZero n] {B : ℝ} (hB : 0 < B) (hl : 1 ≤ log n)
    (M : Finset ℕ) (hM : ∀ m ∈ M, FourPrimeProduct m ∧ m.Coprime n ∧ (m : ℝ) ≤ B)
    (hCn : M.card < n) (hC : 1000 * (log n) ^ 4 ≤ (M.card : ℝ))
    (hCB : 100 * B ^ (2 / 3 : ℝ) * (log n) ^ 3 ≤ M.card) (h : ZMod n) (hh : h ≠ 0) :
    log n ≤ 2 * ∑ m ∈ M, phaseDistance (h * (m : ZMod n)⁻¹)^2 := by
  let L := log (n : ℝ)
  let C : ℝ := M.card
  let d := C / (800 * B * L ^ 4)
  let f := fun m : ℕ ↦ phaseDistance (h * (m : ZMod n)⁻¹)
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hd : 0 ≤ d := by dsimp only [d, C]; positivity
  have hL₄ : 1 ≤ L ^ 4 := one_le_pow₀ hl
  have hBd : B * d = C / (800 * L ^ 4) := by dsimp [d]; field_simp
  have hbound : B*d + 1 ≤ (n : ℝ)-1 := by
    have hle : C / (800 * L ^ 4) ≤ C / 800 := div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by norm_num) (by linarith only [hL₄])
    have hn : C < n := Nat.cast_lt.mpr hCn
    change 1000 * L ^ 4 ≤ C at hC
    rw [hBd]; linarith only [hle, hL₄, hC, hn]
  have hc := small_phase_count h hh M hB.le hd hbound hM
  let bad := M.filter (fun m ↦ f m ≤ d)
  let good := M.filter (fun m ↦ ¬ f m ≤ d)
  have hbad : (bad.card : ℝ) ≤ C / 2 := by
    have he : (2 * (B*d+1) + 1) * (81 * L ^ 4) = (81/400) * C + 243 * L ^ 4 := by
      rw [hBd]; field_simp; ring
    change (bad.card : ℝ) ≤ (2 * (B*d+1) + 1) * (81 * L ^ 4) at hc
    change 1000 * L^4 ≤ C at hC
    rw [he] at hc; linarith only [hc,hC]
  have hsplit : (bad.card : ℝ) + good.card = C := by
    change ((bad.card : ℝ) + good.card) = (M.card : ℝ)
    exact_mod_cast (show bad.card + good.card = M.card from
      card_filter_add_card_filter_not (s := M) (fun m ↦ f m ≤ d))
  have hgood : C / 2 ≤ (good.card : ℝ) := by linarith
  have hsum : C / 2 * d ^ 2 ≤ ∑ m ∈ M, (f m)^2 := calc
    _ ≤ good.card * d ^ 2 := mul_le_mul_of_nonneg_right hgood (sq_nonneg _)
    _ = ∑ _ ∈ good, d ^ 2 := by simp
    _ ≤ ∑ m ∈ good, (f m)^2 := sum_le_sum fun m hm ↦
      pow_le_pow_left₀ hd (lt_of_not_ge (mem_filter.mp hm).2).le 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ sq_nonneg _)
  have hroot : (B^(2 / 3 : ℝ))^3 = B^2 := by rw [← rpow_mul_natCast hB.le]; norm_num
  have hcube := pow_le_pow_left₀ (by positivity) hCB 3
  change (100 * B^(2 / 3 : ℝ) * L ^ 3)^3 ≤ C^3 at hcube
  simp only [mul_pow, hroot, ← pow_mul] at hcube
  norm_num at hcube
  have henergy : L ≤ C * d ^ 2 := by
    dsimp only [d]
    field_simp
    nlinarith only [hcube, mul_nonneg (sq_nonneg B) (pow_nonneg hL.le 9)]
  change L ≤ 2 * ∑ m ∈ M, (f m)^2
  linarith only [henergy, hsum]

/-- For fewer than `n` four-prime cofactors bounded by `B > 0` and coprime to `n`, every
residue is reached if `log n ≥ 1` and the cardinality is at least both `1000 (log n)^4`
and `100 B^(2/3) (log n)^3`. These sufficient bounds are tailored to the large deletion range. -/
public theorem four_prime_inverse_subset {n : ℕ} [NeZero n] {B : ℝ} (hB : 0 < B) (hl : 1 ≤ log n)
    (M : Finset ℕ) (hM : ∀ m ∈ M, FourPrimeProduct m ∧ m.Coprime n ∧ (m : ℝ) ≤ B)
    (hCn : M.card < n) (hC : 1000 * (log n) ^ 4 ≤ (M.card : ℝ))
    (hCB : 100 * B ^ (2 / 3 : ℝ) * (log n) ^ 3 ≤ M.card) (a : ZMod n) :
    ∃ U ⊆ M, (∑ m ∈ U, (m : ZMod n)⁻¹) = a :=
  exists_inverse_subset_of_phase_sum M (enough_energy hB hl M hM hCn hC hCB) a

end MathlibExt.NumberTheory.DenseEgyptian

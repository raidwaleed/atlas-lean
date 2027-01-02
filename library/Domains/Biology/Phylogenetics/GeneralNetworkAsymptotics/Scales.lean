/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.NormalNetworkCount.Assembly
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import MathlibExt.Probability.LocalDeMoivreLaplace

/-!
# Factorial scales for phylogenetic networks

Separating the central binomial probability from a falling factorial leaves just one
factorial to approximate by Stirling's formula in either labeling.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

open FewReticulationNetworkCounts Filter Asymptotics
open Real ProbabilityTheory

/-- For natural `ℓ` and `r`, set `n = 2ℓ + r - 1` using natural subtraction. The scale is
`n! (n - 1)! / (ℓ! (ℓ - 1)! 2^(ℓ - 1))`, with all indices in `ℕ`. -/
def regularScale (ℓ r : ℕ) : ℝ :=
  let n := 2 * ℓ + r - 1
  (n.factorial : ℝ) * (n - 1).factorial / (ℓ.factorial * ((ℓ - 1).factorial : ℝ) * 2 ^ (ℓ - 1))

/-- The coefficient `√2 / (4^k k!)` for a natural number `k`. -/
def coeff (k : ℕ) : ℝ := Real.sqrt 2 / (4 ^ k * (k.factorial : ℝ))

/-- The zero-displacement case of `ProbabilityTheory.local_deMoivreLaplace_half_of_tendsto`. -/
private theorem central_mass : (fun ℓ : ℕ => binomProbHalf (2 * ℓ) ℓ) ~[atTop]
    (fun ℓ => (√(π * ℓ))⁻¹) := by
  simpa using local_deMoivreLaplace_half_of_tendsto (k := fun _ => 0) (x := 0) (by simp)

private theorem regularScale_eq (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    let n := 2 * ℓ + m
    regularScale ℓ (m + 1) = (n.factorial : ℝ) * 2 ^ ℓ * binomProbHalf (2 * ℓ) ℓ *
      (2 * ℓ / (n : ℝ)) * n.descFactorial m := by
  intro n
  have hn : 0 < n := by unfold n; omega
  have hd : ((2 * ℓ).factorial : ℝ) * n.descFactorial m = (n : ℝ) * (n - 1).factorial := by
    norm_cast
    rw [Nat.mul_factorial_pred hn.ne', ← Nat.factorial_mul_descFactorial (show m ≤ n by omega),
      show n - m = 2 * ℓ by omega]
  have hp : (2 : ℝ) ^ (ℓ - 1) = 2 ^ ℓ / 2 := by
    rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel hℓ]
  rw [regularScale, binomProbHalf, Nat.cast_choose ℝ (by omega), show 2 * ℓ - ℓ = ℓ by omega,
    pow_mul', hp]
  simp only [show 2 * ℓ + (m + 1) - 1 = n by omega]
  rw [← Nat.mul_factorial_pred hℓ.ne', Nat.cast_mul]
  have hf := Nat.factorial_pos (ℓ - 1)
  field_simp
  linear_combination -hd

/-- As `ℓ` tends to infinity, twice the number of vertex-labeled normal networks with one
reticulation and `2ℓ + 1` vertices is asymptotic to `regularScale ℓ 2`. -/
theorem normal_equiv : IsEquivalent atTop
    (fun ℓ : ℕ => (vertexLabelledNormalCount 1 (2 * ℓ + 1) : ℝ) * 2) (fun ℓ => regularScale ℓ 2) :=
  have hshift : (fun ℓ : ℕ => (ℓ : ℝ) + 2) ~[atTop] (fun ℓ => (ℓ : ℝ)) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  have hmain : Tendsto (fun ℓ : ℕ => binomProbHalf (2 * ℓ) ℓ * ℓ) atTop atTop := by
    apply (central_mass.mul (IsEquivalent.refl (u := fun ℓ : ℕ => (ℓ : ℝ)))).symm.tendsto_atTop
    refine ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.sqrt_pos.mpr Real.pi_pos)).congr (fun ℓ => ?_)
    simp only [Function.comp_apply, Pi.mul_apply, Real.sqrt_mul Real.pi_pos.le]
    rw [mul_inv, mul_assoc, inv_mul_eq_div, inv_mul_eq_div, Real.div_sqrt]
  have h := (IsEquivalent.refl.mul hshift).add_const_of_norm_tendsto_atTop
    (c := -(3 / 2)) (tendsto_norm_atTop_atTop.comp hmain)
  have h' := (IsEquivalent.refl (u := fun ℓ : ℕ => ((2 * ℓ + 1).factorial : ℝ) * 2 ^ ℓ * 2)).mul h
  (h'.congr_left (by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hc := congrArg (Rat.cast : ℚ → ℝ) (normalCount_one ℓ hℓ)
    push_cast at hc
    rw [hc, zpow_neg, zpow_natCast]
    simp only [Pi.mul_apply, binomProbHalf, pow_mul']
    field_simp
    ring)).congr_right (by
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    rw [regularScale_eq ℓ 1 hℓ, Nat.descFactorial_one]
    simp only [Pi.mul_apply]
    field_simp)

/-- `IsEquivalent.add_const_of_norm_tendsto_atTop` for the fixed shift in the vertex count. -/
private theorem size_equiv (m : ℕ) : (fun ℓ : ℕ => ((2 * ℓ + m : ℕ) : ℝ)) ~[atTop]
    (fun ℓ => 2 * (ℓ : ℝ)) := by
  push_cast
  exact IsEquivalent.refl.add_const_of_norm_tendsto_atTop
    (tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))

-- The same approximation works in both labelings: keep the vertex factorial exact.
private theorem regularScale_equiv (m : ℕ) : (fun ℓ => regularScale ℓ (m + 1)) ~[atTop]
    (fun ℓ => let n := 2 * ℓ + m
              (n.factorial : ℝ) * 2 ^ ℓ / √(π * ℓ) * (n : ℝ) ^ m) := by
  let n (ℓ : ℕ) := 2 * ℓ + m
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun ℓ => by dsimp [n, id]; omega) tendsto_id
  have hratio := (IsEquivalent.refl (u := fun ℓ : ℕ => 2 * (ℓ : ℝ))).div (size_equiv m)
  have h := (IsEquivalent.refl (u := fun ℓ => ((n ℓ).factorial : ℝ) * 2 ^ ℓ)).mul central_mass
  refine (((h.mul hratio).mul ((isEquivalent_descFactorial m).comp_tendsto hn)).congr_left
    ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    exact (regularScale_eq ℓ m hℓ).symm
  · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, div_self (by positivity :
      (2 : ℝ) * ℓ ≠ 0), mul_one, ← div_eq_mul_inv, n]

/-- For fixed `k ≥ 1` and `n = 2ℓ + 2k - 1`, as `ℓ` tends to infinity,
`regularScale ℓ (2k) / (2^k k!)` is asymptotic to
`coeff k (1 - (-1)^n) (√2 / exp 1)^n n^(n + 2k - 1)`. -/
theorem vertex_equiv (k : ℕ) (hk : 1 ≤ k) : IsEquivalent atTop
    (fun ℓ : ℕ => regularScale ℓ (2*k) / (2^k * (k.factorial : ℝ)))
    (fun ℓ => let n := 2*ℓ + 2*k - 1;
      coeff k * (1 - (-1 : ℝ)^n) * (Real.sqrt 2 / Real.exp 1)^n * (n : ℝ)^(n + 2*k - 1)) := by
  let m := 2 * k - 1
  let n (ℓ : ℕ) := 2 * ℓ + m
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun ℓ => by dsimp [n, id]; omega) tendsto_id
  -- Only the square root in Stirling's formula may ignore the fixed shift in `n`.
  have hsqrt : (fun ℓ => √(2 * (n ℓ : ℝ) * π)) ~[atTop]
      (fun ℓ => √(2 * (2 * (ℓ : ℝ)) * π)) := by
    have h := ((IsEquivalent.refl (u := fun _ => (2 : ℝ))).mul (size_equiv m)).mul
      (IsEquivalent.refl (u := fun _ => π))
    simpa only [Pi.pow_def, Pi.mul_def, ← Real.sqrt_eq_rpow, n] using
      h.rpow (r := 1 / 2) (fun ℓ => by simp only [Pi.mul_apply, Pi.zero_apply]; positivity)
  have hs := (Stirling.factorial_isEquivalent_stirling.comp_tendsto hn).trans
    (hsqrt.mul (IsEquivalent.refl (u := fun ℓ => ((n ℓ : ℝ) / exp 1) ^ n ℓ)))
  have h := (regularScale_equiv m).trans
    (((hs.mul (IsEquivalent.refl (u := fun ℓ => (2 : ℝ) ^ ℓ))).div
      (IsEquivalent.refl (u := fun ℓ : ℕ => √(π * ℓ)))).mul
        (IsEquivalent.refl (u := fun ℓ => (n ℓ : ℝ) ^ m)))
  rw [show m + 1 = 2 * k by omega] at h
  refine (h.div (IsEquivalent.refl (u := fun _ => 2 ^ k * (k.factorial : ℝ)))).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
  have hodd : Odd (n ℓ) := Nat.odd_iff.mpr (by unfold n m; omega)
  have hpow : √2 ^ n ℓ = (2 : ℝ) ^ ℓ * 2 ^ k / √2 := by
    rw [eq_div_iff (by positivity), ← pow_succ,
      show n ℓ + 1 = 2 * (ℓ + k) by unfold n m; omega, pow_mul, Real.sq_sqrt (by norm_num), pow_add]
  simp only [Pi.div_apply, Pi.mul_apply, show 2 * ℓ + 2 * k - 1 = n ℓ by unfold n m; omega]
  rw [show 2 * (2 * (ℓ : ℝ)) * π = 2 ^ 2 * (π * ℓ) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num), coeff, hodd.neg_one_pow, sub_neg_eq_add, one_add_one_eq_two,
    div_pow, div_pow, hpow, show n ℓ + 2 * k - 1 = n ℓ + m by omega, pow_add _ (n ℓ) m,
    show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm (2 : ℝ) 2 k]
  have hf := Nat.factorial_pos k
  field_simp

/-- For fixed `k ≥ 1`, as `ℓ` tends to infinity, the scale `regularScale ℓ (2k) / (2^k k!)`
multiplied by `ℓ! / (2ℓ + 2k - 1)!` is asymptotic to
`2^(3k - 1) coeff k (2 / exp 1)^ℓ ℓ^(ℓ + 2k - 1)`. -/
theorem leaf_equiv (k : ℕ) (hk : 1 ≤ k) : IsEquivalent atTop
    (fun ℓ : ℕ => (ℓ.factorial : ℝ) / (2*ℓ+2*k-1).factorial *
      (regularScale ℓ (2*k) / (2^k * (k.factorial : ℝ))))
    (fun ℓ => (2 : ℝ)^(3*k-1) * coeff k * (2 / Real.exp 1)^ℓ * (ℓ : ℝ)^(ℓ+2*k-1)) := by
  let m := 2 * k - 1
  let n (ℓ : ℕ) := 2 * ℓ + m
  have h := (regularScale_equiv m).trans
    ((IsEquivalent.refl (u := fun ℓ => ((n ℓ).factorial : ℝ) * 2 ^ ℓ / √(π * ℓ))).mul
      ((size_equiv m).pow m))
  rw [show m + 1 = 2 * k by omega] at h
  have hs := Stirling.factorial_isEquivalent_stirling.div
    (IsEquivalent.refl (u := fun ℓ => ((n ℓ).factorial : ℝ)))
  refine ((hs.mul (h.div (IsEquivalent.refl (u := fun _ => 2 ^ k * (k.factorial : ℝ))))).congr_left
    ?_).congr_right ?_
  · exact Eventually.of_forall fun ℓ => by
      simp only [Pi.mul_apply, Pi.div_apply, show 2 * ℓ + 2 * k - 1 = n ℓ by unfold n m; omega]
  · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    rw [show 2 * (ℓ : ℝ) * π = 2 * (π * ℓ) by ring, Real.sqrt_mul (by norm_num), coeff,
      show 3 * k - 1 = m + k by omega, show ℓ + 2 * k - 1 = ℓ + m by omega, pow_add,
      pow_add, div_pow, div_pow, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      pow_right_comm (2 : ℝ) 2 k]
    have hf := Nat.factorial_pos (n ℓ)
    have hkf := Nat.factorial_pos k
    field_simp

end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

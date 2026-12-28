/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CutoffScale
import MathlibExt.NumberTheory.PrimeCounting.AverageOmegaHFree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime reciprocal mass near the large cutoff

Remove the proper powers from the logarithmically weighted von Mangoldt sum, then
remove the prime logarithms using their common range between the two endpoints.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

/-- The primes strictly above `x/(log x)^22` and at most `x`. -/
@[expose] public noncomputable def largePrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊largePowerCutoff x⌋₊ ⌊x⌋₊).filter Nat.Prime

/-- For `z > 0`, the nonprime von Mangoldt weights divided by their arguments on `(z,x]`
are nonnegative and sum to at most `(ψ(x) − θ(x)) / z`. -/
public theorem scaled_nonprime_weight {x z : ℝ} (hz : 0 < z) :
    0 ≤ (∑ q ∈ (Ioc ⌊z⌋₊ ⌊x⌋₊).filter (fun q ↦ ¬Nat.Prime q), vonMangoldt q / q) ∧
    (∑ q ∈ (Ioc ⌊z⌋₊ ⌊x⌋₊).filter (fun q ↦ ¬Nat.Prime q), vonMangoldt q / q) ≤
      (psi x - theta x) / z := by
  refine ⟨sum_nonneg (fun _ _ ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)), ?_⟩
  rw [psi_sub_theta_eq_sum_not_prime, Finset.sum_div]
  calc
    _ ≤ ∑ q ∈ (Ioc ⌊z⌋₊ ⌊x⌋₊).filter (fun q ↦ ¬Nat.Prime q), vonMangoldt q / z := by
      apply sum_le_sum
      intro q hq
      have hl := (Nat.floor_lt hz.le).mp (mem_Ioc.mp (mem_filter.mp hq).1).1
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg hz hl.le
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ div_nonneg vonMangoldt_nonneg hz.le)
      intro q hq
      obtain ⟨⟨hl, hu⟩, hp⟩ := (show (_ < q ∧ q ≤ _) ∧ ¬q.Prime from by
        simpa only [mem_filter, mem_Ioc] using hq)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hu⟩, hp⟩

private theorem prime_log_sum_error : ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ largePrimes x, log p / p) - 22 * log (log x)| ≤ 20 + 2 * log 4 := by
  filter_upwards [eventually_largePowerCutoff_bounds, eventually_proper_power_error,
    tendsto_largePowerCutoff.eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hband hnp hz₁ hlx hx₁
  let z := largePowerCutoff x
  have hz₀ := zero_lt_one.trans_le hz₁
  let I := Ioc ⌊z⌋₊ ⌊x⌋₊
  let W := fun (q : ℕ) ↦ vonMangoldt q / q
  have hsum := sum_Ioc_consecutive W (Nat.zero_le ⌊z⌋₊) (Nat.floor_mono hband.2)
  have hpartition := sum_filter_add_sum_filter_not I Nat.Prime W
  have hpr : (∑ p ∈ I.filter Nat.Prime, W p) = ∑ p ∈ largePrimes x, log p / p :=
    sum_congr rfl fun p hp ↦ by rw [show W p = vonMangoldt p / p from rfl,
      vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [hpr] at hpartition
  have hnon := scaled_nonprime_weight (x := x) hz₀
  have hn : (∑ q ∈ I.filter (fun q ↦ ¬Nat.Prime q), W q) ≤ 2 := hnon.2.trans (hnp.trans
    ((div_le_iff₀ (log_pos hx₁)).mpr (by linarith)))
  have hnon₀ : 0 ≤ ∑ q ∈ I.filter (fun q ↦ ¬Nat.Prime q), W q := hnon.1
  have hW (y : ℝ) (hy : 1 ≤ y) : |(∑ q ∈ Ioc 0 ⌊y⌋₊, W q) - log y| ≤ log 4 + 6 := by
    simpa only [W, ← Icc_add_one_left_eq_Ioc, zero_add] using
      MetaMathlibExt.abs_sum_vonMangoldt_div_sub_log_le y hy
  change (∑ q ∈ Ioc 0 ⌊z⌋₊, W q) + (∑ q ∈ I, W q) = _ at hsum
  obtain ⟨hxL, hxU⟩ := abs_le.mp (hW x hx₁.le)
  obtain ⟨hzL, hzU⟩ := abs_le.mp (hW z hz₁)
  have he : log z = log x - 22 * log (log x) := log_largePowerCutoff hx₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Eventually the reciprocal sum over `x/(log x)^22 < p ≤ x`, multiplied by `log x`,
differs from `22 log(log x)` by at most a fixed constant. -/
public theorem eventually_large_prime_mass : ∀ᶠ x : ℝ in atTop,
    |(log x) * (∑ p ∈ largePrimes x, (1 : ℝ) / p) - 22 * log (log x)| ≤ 1040 + 2 * log 4 := by
  let C := 20 + 2 * log 4
  have hsq := ((isLittleO_pow_log_id_atTop (n := 2)).bound zero_lt_one)
  filter_upwards [prime_log_sum_error, eventually_largePowerCutoff_bounds,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop C,
    tendsto_log_atTop.eventually hsq, tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hW hb hC hsq hxlog hx
  let z := largePowerCutoff x
  let ell := log (log x)
  let S := ∑ p ∈ largePrimes x, (1 : ℝ) / p
  let W := ∑ p ∈ largePrimes x, log p / p
  have hpos := zero_lt_one.trans hx
  have hspos := sqrt_pos.mpr hpos
  have hz₀ : 0 < z := hspos.trans_le hb.1
  have hℓ : 0 < ell := log_pos hxlog
  change ‖ell ^ 2‖ ≤ 1 * ‖id (log x)‖ at hsq
  simp only [id, norm_eq_abs, abs_of_nonneg (sq_nonneg ell), abs_of_pos (log_pos hx), one_mul]
    at hsq
  change C ≤ ell at hC
  have hpair (p : ℕ) (hp : p ∈ largePrimes x) : z ≤ p ∧ (p : ℝ) ≤ x := by
    obtain ⟨h, _⟩ := mem_filter.mp hp
    exact ⟨((Nat.floor_lt hz₀.le).mp (mem_Ioc.mp h).1).le,
      (Nat.cast_le.mpr (mem_Ioc.mp h).2).trans (Nat.floor_le hpos.le)⟩
  have hs₀ : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  have hlo : log z * S ≤ W := by
    change log z * (∑ p ∈ largePrimes x, (1 : ℝ) / p) ≤ ∑ p ∈ largePrimes x, log p / p
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_right (log_le_log hz₀ (hpair p hp).1) (Nat.cast_nonneg p)
  have hup : W ≤ log x * S := by
    change (∑ p ∈ largePrimes x, log p / p) ≤ log x * ∑ p ∈ largePrimes x, (1 : ℝ) / p
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_right (log_le_log (hz₀.trans_le (hpair p hp).1) (hpair p hp).2)
        (Nat.cast_nonneg p)
  have hlogz : log x / 2 ≤ log z := by simpa only [log_sqrt hpos.le] using log_le_log hspos hb.1
  have he : log z = log x - 22 * ell := log_largePowerCutoff hx
  change |W - 22 * ell| ≤ C at hW
  obtain ⟨h₁, h₂⟩ := abs_le.mp hW
  have hS : S ≤ 46 * ell / log x := (le_div_iff₀ (log_pos hx)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hlogz hs₀, hlo, h₂, hC])
  have herr : 22 * ell * S ≤ 1012 := calc
    _ ≤ 22 * ell * (46 * ell / log x) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 1012 * ell ^ 2 / log x := by ring
    _ ≤ _ := (div_le_iff₀ (log_pos hx)).mpr (by linarith only [hsq])
  change |log x * S - 22 * ell| ≤ _
  rw [he] at hlo
  dsimp [C] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁, hup], by linarith only [h₂, hlo, herr]⟩

end MathlibExt.NumberTheory.DenseEgyptian

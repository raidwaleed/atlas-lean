/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic

/-!
# Tails of shifted factorial series

`MathlibExt.factorial_tail_disk_max` gives the maximum modulus of each tail on a closed disk
and an explicit bound for it.
-/

open Filter
open scoped Nat

namespace MathlibExt

/-- **Uniform tails of shifted factorial series.** For nonnegative integers $m,N$ and a real
radius $R\ge 0$, the series $\sum_{n\ge 0} z^n/(n+m)!$ converges absolutely and uniformly on
$|z|\le R$. The tail starting at $N$ attains its maximum modulus at $z=R$, with
$$
\max_{|z|\le R}\left|\sum_{n=N}^\infty \frac{z^n}{(n+m)!}\right|
=\sum_{n=N}^\infty \frac{R^n}{(n+m)!}\le \frac{R^N e^R}{(N+m)!}.
$$
Here $R^0=1$ even for $R=0$. -/
public theorem factorial_tail_disk_max (m N : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    let s := {z : ℂ | ‖z‖ ≤ R}
    let f := fun (n : ℕ) (z : ℂ) ↦ z ^ n / ((n + m)! : ℂ)
    let u := fun z : ℂ ↦ ∑' j : ℕ, f (N + j) z
    let r := ∑' j : ℕ, R ^ (N + j) / ((N + j + m)! : ℝ)
    (∀ z ∈ s, Summable (fun n ↦ ‖f n z‖)) ∧
      TendstoUniformlyOn (fun k z ↦ ∑ i ∈ Finset.range k, f i z) (fun z ↦ ∑' i, f i z) atTop s ∧
      IsGreatest ((fun z ↦ ‖u z‖) '' s) r ∧ ‖u R‖ = r ∧ r ≤ R ^ N * Real.exp R / (N + m)! := by
  intro s f u r
  let b (n : ℕ) := R ^ n / ((n + m)! : ℝ)
  have hpos (n : ℕ) : 0 ≤ b n := div_nonneg (pow_nonneg hR _) (Nat.cast_nonneg _)
  have majorant (n : ℕ) (z : ℂ) (hz : z ∈ s) : ‖f n z‖ ≤ b n := by
    simp only [f, b, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n) (Nat.cast_nonneg _)
  -- The same comparison works for the whole series and for every starting index k.
  have bound (k j : ℕ) : b (k + j) ≤ R ^ k / (k + m)! * (R ^ j / j !) := by
    unfold b
    rw [pow_add, div_mul_div_comm, Nat.add_right_comm k j m, ← Nat.cast_mul]
    apply div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hR _) (pow_nonneg hR _))
    · exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (k + m) j))
  have hsum (k : ℕ) : Summable (fun j ↦ b (k + j)) :=
    Summable.of_nonneg_of_le (fun _ ↦ hpos _) (bound k)
      ((Real.summable_pow_div_factorial R).mul_left _)
  have hfull : Summable b := by simpa only [zero_add] using hsum 0
  have attain : ‖u R‖ = r := by
    have hu : u R = (r : ℂ) := by
      simp only [u, f, r, Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast]
    rw [hu, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun j ↦ hpos (N + j))]
  have hmem : (R : ℂ) ∈ s := by simp [s, Complex.norm_real, Real.norm_of_nonneg hR]
  refine ⟨?_, tendstoUniformlyOn_tsum_nat hfull majorant, ⟨⟨R, hmem, attain⟩, ?_⟩, attain, ?_⟩
  · intro z hz
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ majorant n z hz) hfull
  · rintro _ ⟨z, hz, rfl⟩
    exact tsum_of_norm_bounded (hsum N).hasSum fun j ↦ majorant (N + j) z hz
  · refine ((hsum N).tsum_le_tsum (bound N)
      ((Real.summable_pow_div_factorial R).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, div_mul_eq_mul_div, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end MathlibExt

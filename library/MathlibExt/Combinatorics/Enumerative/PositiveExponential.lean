/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.MvPowerSeries.Exponential
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Positivity

/-!
# Eventual positivity for a formal exponential

Let `G` be a real formal power series with zero constant term and nonnegative coefficients.
If the positive degrees with strictly positive coefficients have gcd one, then for all
sufficiently large `n`, the coefficient of degree `n` of the formal exponential of `G` is
strictly positive.

Source: Burris and Yeats, *Sufficient Conditions for Labelled 0–1 Laws*, §3, equation (2)
and the following sentence (not read; unverified).
-/

namespace MathlibExt.Combinatorics

open PowerSeries Finset

private theorem nonneg_pow {G : PowerSeries ℝ} (hg : ∀ j, 0 ≤ coeff j G) (r n : ℕ) :
    0 ≤ coeff n (G ^ r) := by
  induction r generalizing n with
  | zero => rw [pow_zero, coeff_one]; split <;> simp
  | succ r ih =>
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun p _ => mul_nonneg (ih p.1) (hg p.2)

private theorem power_witness {G : PowerSeries ℝ} (hg : ∀ j, 0 ≤ coeff j G) (n : ℕ)
    (hn : n ∈ AddSubmonoid.closure {j : ℕ | 0 < j ∧ 0 < coeff j G}) :
    ∃ r ≤ n, 0 < coeff n (G ^ r) := by
  induction hn using AddSubmonoid.closure_induction with
  | mem j hj => exact ⟨1, hj.1, by simpa using hj.2⟩
  | zero => exact ⟨0, le_rfl, by simp [coeff_one]⟩
  | add i j _ _ hi hj =>
    obtain ⟨r, hr, hri⟩ := hi
    obtain ⟨s, hs, hsj⟩ := hj
    refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
    rw [pow_add, coeff_mul]
    exact sum_pos' (fun p _ => mul_nonneg (nonneg_pow hg r p.1) (nonneg_pow hg s p.2))
      ⟨(i, j), mem_antidiagonal.mpr rfl, mul_pos hri hsj⟩

/-- **Eventual positivity of `exp(G)` for a real formal power series `G` with nonnegative
coefficients, zero constant term and gcd-one support.** Let `G` be a real formal power series
with zero constant term
and nonnegative coefficients. If the set of positive degrees `j` with `coeff j G > 0` has gcd
one, then there exists a natural number `N` such that `coeff n (expOfConstantCoeffZero G h₀) > 0`
for every natural `n ≥ N`. The page also specifies that this set is nonempty, which follows
from its gcd being one.

Source: Burris and Yeats, *Sufficient Conditions for Labelled 0–1 Laws*, §3, equation (2)
and the following sentence (not read; unverified). -/
public theorem exp_eventually_positive (G : PowerSeries ℝ) (h₀ : constantCoeff G = 0)
    (hg : ∀ j, 0 ≤ coeff j G) (h : Nat.setGcd {j : ℕ | 0 < j ∧ 0 < coeff j G} = 1) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < coeff n (MvPowerSeries.expOfConstantCoeffZero G h₀) := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge {j : ℕ | 0 < j ∧ 0 < coeff j G}
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨r, hr, hpos⟩ := power_witness hg n (hN n hn (by rw [h]; exact one_dvd _))
  have eq : coeff n (MvPowerSeries.expOfConstantCoeffZero G h₀) =
      coeff n (MvPowerSeries.expTrunc (n + 1) G) := by
    exact MvPowerSeries.coeff_expOfConstantCoeffZero G h₀ (Finsupp.single () n)
      (by rw [Finsupp.degree_single]; exact Nat.lt_succ_self n)
  rw [eq, MvPowerSeries.expTrunc, map_sum]
  have term (j : ℕ) : coeff n (((j.factorial : ℚ)⁻¹) • G ^ j) =
      (j.factorial : ℝ)⁻¹ * coeff n (G ^ j) := by
    rw [coeff_smul, Algebra.smul_def, map_inv₀, map_natCast]
  change 0 < ∑ j ∈ range (n + 1), coeff n (((j.factorial : ℚ)⁻¹) • G ^ j)
  simp only [term]
  refine sum_pos' (fun j _ => mul_nonneg (by positivity) (nonneg_pow hg j n)) ?_
  exact ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr), mul_pos (by positivity) hpos⟩

end MathlibExt.Combinatorics

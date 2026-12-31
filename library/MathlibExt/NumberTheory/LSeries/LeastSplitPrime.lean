/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.NumberTheory.LSeries.Burgess.Imprimitive
import MathlibExt.NumberTheory.LSeries.SiegelTheorem
import MathlibExt.NumberTheory.DirichletAbelSeries
import MathlibExt.NumberTheory.DivisorCountRpow
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A small split prime for every quadratic character

For all sufficiently large `q`, every Dirichlet character `χ` modulo `q` with `χ ^ 2 = 1`, the
trivial character included, takes the value `1` at some prime `p ≤ q ^ (7/16)`
(`DirichletCharacter.eventually_exists_prime_le_rpow_apply_eq_one`). The proof compares two
bounds for the divisor sums `f m = ∑_{d ∣ m} χ d` over `0 < m ≤ X`, `X = ⌊q ^ (7/16)⌋`, under
the assumption that no prime `p ≤ X` has `χ p = 1`; it uses Burgess's bound for `r = 2` only.

## 1. A lower bound from small interval sums

For any `ψ : ℕ → ℝ` with `|ψ| ≤ 1`, absolute values of sums over intervals `(a, b]` at most
`K √(b - a)`, and Abel's series `∑ₙ (ψ 1 + ⋯ + ψ (n + 1)) (1/(n+1) - 1/(n+2))` of sum `L`,
and for `1 ≤ Y ≤ X`, `X L ≤ ∑_{m ≤ X} ∑_{d ∣ m} ψ d + Y + 4 K X / √Y`
(`mul_le_sum_sum_divisors_add`). Write the double sum as `∑_{d ≤ X} ψ d ⌊X / d⌋` and split it
at `Y`: for `d ≤ Y`, replacing `⌊X / d⌋` by `X / d` costs at most `Y`, and by Abel summation
`∑_{d ≤ Y} ψ d / d` is within `2 K / √Y` of `L` (`abs_sub_sum_div_le`); for `d > Y`, counting
the pairs `(a, d)` with `a d ≤ X` by `a ≤ X / Y` gives at most `2 K X / √Y`
(`abs_sum_Ioc_mul_div_le`).

## 2. An upper bound without split primes

If `χ ^ 2 = 1` and `χ p ≠ 1` for every prime `p ≤ X`, then for `0 < m ≤ X` the value
`zetaMul χ m` is `0`, or `1` at a number `d s ^ 2` with `d ∣ q` (`zetaMul_eq_zero_or_of_le`, by
multiplicativity: at a prime power `p ^ k` it is `1` when `p ∣ q`, and `1` or `0` as `k` is
even or odd when `χ p = -1`). Hence the real parts of these values add up to at most `τ(q) √X`
(`sum_re_zetaMul_le`), where `τ(q)` is the number of divisors of `q`.

## 3. The comparison

With `t = q ^ (1/256)`, `X = ⌊t ^ 112⌋`, `Y = ⌊t ^ 104⌋` and `τ(q) ≤ C t`, the upper bound is
at most `C t ^ 57`. For `χ = 1` each value is at least `1`, so the sum is at least
`X ≥ t ^ 112 - 1`. Otherwise part 1 applies to `ψ m = Re (χ m)`, with
`K = q ^ (3/16 + 1/128) = t ^ 50` from `DirichletCharacter.eventually_norm_sum_Ioc_le`, with `L`
the real part of `L(1, χ)` by `MathlibExt.NumberTheory.dirichlet_abel_series` at `s = 1`, and
with Siegel's theorem `exists_mul_rpow_le_LFunction_apply_one`, `L ≥ c / t`. The main term
`X L ≥ c t ^ 111 - c / t` then exceeds the error terms `t ^ 104`, `8 t ^ 110` and `C t ^ 57` for
large `t` (`eventually_bookkeeping`).
-/

open Filter Finset Topology

namespace MathlibExt.NumberTheory.LeastSplitPrime

/-! ## 1. A lower bound from small interval sums -/

/- The sum over `m ≤ X` of the divisor sums of `ψ`, counted by divisors. -/
private theorem sum_sum_divisors_eq (ψ : ℕ → ℝ) (X : ℕ) :
    ∑ m ∈ Ioc 0 X, ∑ d ∈ m.divisors, ψ d = ∑ d ∈ Ioc 0 X, ψ d * ((X / d : ℕ) : ℝ) := by
  calc ∑ m ∈ Ioc 0 X, ∑ d ∈ m.divisors, ψ d
      = ∑ m ∈ Ioc 0 X, (toArithmeticFunction ψ * ArithmeticFunction.zeta) m := by
        refine sum_congr rfl fun m _ ↦ ?_
        rw [ArithmeticFunction.coe_mul_zeta_apply]
        refine sum_congr rfl fun d hd ↦ ?_
        simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
    _ = ∑ d ∈ Ioc 0 X, toArithmeticFunction ψ d * ((X / d : ℕ) : ℝ) :=
        ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ _
    _ = ∑ d ∈ Ioc 0 X, ψ d * ((X / d : ℕ) : ℝ) := by
        refine sum_congr rfl fun d hd ↦ ?_
        simp [toArithmeticFunction, (mem_Ioc.mp hd).1.ne']

/- `1 / (√(m + 1) · (m + 2)) ≤ 2 / √m - 2 / √(m + 1)` for `m ≥ 1`. -/
private lemma inv_sqrt_mul_le {m : ℝ} (hm : 1 ≤ m) :
    1 / (Real.sqrt (m + 1) * (m + 2)) ≤ 2 / Real.sqrt m - 2 / Real.sqrt (m + 1) := by
  set a := Real.sqrt m with ha
  set b := Real.sqrt (m + 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = m := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(b - a) (a + b) = 1` and `a b ≤ b ^ 2`
  have hprod : (b - a) * (a + b) = 1 := by nlinarith
  have hab2 : a * b ≤ b ^ 2 := by nlinarith
  nlinarith [mul_pos ha0 hb0]

/- `1 / √a ≤ 2 (√a - √(a - 1))`, summed: `∑_{0 < a ≤ A} 1 / √a ≤ 2 √A`. -/
private lemma sum_inv_sqrt_le (A : ℕ) : ∑ a ∈ Ioc 0 A, 1 / Real.sqrt a ≤ 2 * Real.sqrt A := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le A)]
    set s := Real.sqrt A with hs
    set t := Real.sqrt ((A + 1 : ℕ) : ℝ) with ht
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = A := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 = A + 1 := by rw [ht, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hstep : 1 / t ≤ 2 * t - 2 * s := by
      rw [div_le_iff₀ ht0]
      nlinarith [sq_nonneg (t - s)]
    linarith

/- Abel summation: `∑_{d ≤ Y} ψ d / d` is within `2 K / √Y` of the sum `L` of Abel's series. -/
private theorem abs_sub_sum_div_le {ψ : ℕ → ℝ} {K L : ℝ}
    (hK : ∀ a b : ℕ, |∑ m ∈ Ioc a b, ψ m| ≤ K * Real.sqrt ((b : ℝ) - a))
    (hL : HasSum (fun n : ℕ ↦ (∑ j ∈ Icc 1 (n + 1), ψ j) *
      (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) L)
    {Y : ℕ} (hY : 1 ≤ Y) :
    |L - ∑ d ∈ Ioc 0 Y, ψ d / d| ≤ 2 * K / Real.sqrt Y := by
  -- notation: partial sums `A` and weights `w`
  set A : ℕ → ℝ := fun n ↦ ∑ j ∈ Ioc 0 n, ψ j with hA
  set w : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) with hw
  have hL' : HasSum (fun n ↦ A (n + 1) * w n) L := by
    convert hL using 3 with n
    simp only [hA, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have hK0 : 0 ≤ K := by
    have h := hK 0 1
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, Real.sqrt_one, mul_one] at h
    exact (abs_nonneg _).trans h
  -- the finite Abel summation
  have habel (N : ℕ) : ∑ n ∈ range N, A (n + 1) * w n =
      ∑ d ∈ Ioc 0 N, ψ d / d - A N / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp [hA]
    | succ N ih =>
      rw [sum_range_succ, ih, sum_Ioc_succ_top (Nat.zero_le N)]
      have hAN : A (N + 1) = A N + ψ (N + 1) := by
        simp only [hA]
        rw [sum_Ioc_succ_top (Nat.zero_le N)]
      rw [hAN]
      simp only [hw]
      push_cast
      field_simp
      ring
  -- the tail sums `S N`
  set S : ℕ → ℝ := fun N ↦ ∑ n ∈ range N, (A (n + Y + 1) - A Y) * w (n + Y) with hS
  have hSeq (N : ℕ) : S N = ∑ n ∈ range N, A (n + Y + 1) * w (n + Y) -
      A Y * (1 / ((Y : ℝ) + 1) - 1 / (((N + Y : ℕ) : ℝ) + 1)) := by
    simp only [hS, sub_mul, sum_sub_distrib, ← mul_sum]
    congr 2
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      simp only [hw]
      push_cast
      ring
  have hlim : Tendsto S atTop (𝓝 (L - ∑ d ∈ Ioc 0 Y, ψ d / d)) := by
    have h1 := ((hasSum_nat_add_iff' Y).mpr hL').tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ A Y * (1 / ((Y : ℝ) + 1) - 1 / (((N + Y : ℕ) : ℝ) + 1)))
        atTop (𝓝 (A Y * (1 / ((Y : ℝ) + 1) - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat Y)
      refine this.congr fun N ↦ ?_
      simp
    have h3 := h1.sub h2
    simp only [sub_zero] at h3
    rw [show L - ∑ d ∈ Ioc 0 Y, ψ d / d =
        L - ∑ i ∈ range Y, A (i + 1) * w i - A Y * (1 / ((Y : ℝ) + 1)) by
      rw [habel Y]
      ring]
    refine h3.congr fun N ↦ ?_
    rw [hSeq N]
  -- each `S N` is at most `2 K / √Y`
  have hbound (N : ℕ) : |S N| ≤ 2 * K / Real.sqrt Y := by
    set g : ℕ → ℝ := fun m ↦ 2 / Real.sqrt m with hg
    have hterm (n : ℕ) : |(A (n + Y + 1) - A Y) * w (n + Y)| ≤
        K * (g (n + Y) - g (n + Y + 1)) := by
      have hm1 : (1 : ℝ) ≤ ((n + Y : ℕ) : ℝ) := by exact_mod_cast le_add_left hY
      have hdiff : A (n + Y + 1) - A Y = ∑ j ∈ Ioc Y (n + Y + 1), ψ j := by
        simp only [hA]
        rw [← sum_Ioc_consecutive _ (Nat.zero_le Y) (by omega : Y ≤ n + Y + 1)]
        ring
      have hw0 : w (n + Y) = 1 / ((((n + Y : ℕ) : ℝ) + 1) * (((n + Y : ℕ) : ℝ) + 2)) := by
        simp only [hw]
        field_simp
        ring
      have hwpos : 0 ≤ w (n + Y) := by rw [hw0]; positivity
      rw [abs_mul, abs_of_nonneg hwpos, hdiff]
      have h1 := hK Y (n + Y + 1)
      have hlen : ((n + Y + 1 : ℕ) : ℝ) - Y = (n : ℝ) + 1 := by push_cast; ring
      rw [hlen] at h1
      set m : ℝ := ((n + Y : ℕ) : ℝ) with hm
      have hsq : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (m + 1) := by
        apply Real.sqrt_le_sqrt
        rw [hm]
        push_cast
        linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]
      have hkey := inv_sqrt_mul_le hm1
      have hsqpos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by linarith)
      calc |∑ j ∈ Ioc Y (n + Y + 1), ψ j| * w (n + Y)
          ≤ (K * Real.sqrt ((n : ℝ) + 1)) * w (n + Y) := by gcongr
        _ ≤ (K * Real.sqrt (m + 1)) * (1 / ((m + 1) * (m + 2))) := by
          rw [hw0]
          gcongr
        _ = K * (1 / (Real.sqrt (m + 1) * (m + 2))) := by
          have hs2 : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
          rw [mul_assoc, mul_one_div]
          congr 1
          rw [div_eq_div_iff (by positivity) (by positivity)]
          calc Real.sqrt (m + 1) * (Real.sqrt (m + 1) * (m + 2))
              = Real.sqrt (m + 1) ^ 2 * (m + 2) := by ring
            _ = 1 * ((m + 1) * (m + 2)) := by rw [hs2]; ring
        _ ≤ K * (2 / Real.sqrt m - 2 / Real.sqrt (m + 1)) := by gcongr
        _ = K * (g (n + Y) - g (n + Y + 1)) := by
          simp only [hg, hm]
          push_cast
          ring_nf
    have htel : ∑ n ∈ range N, (g (n + Y) - g (n + Y + 1)) = g Y - g (N + Y) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        simp only [add_comm N 1]
        ring_nf
    have hgN : 0 ≤ g (N + Y) := by simp only [hg]; positivity
    calc |S N| ≤ ∑ n ∈ range N, |(A (n + Y + 1) - A Y) * w (n + Y)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range N, K * (g (n + Y) - g (n + Y + 1)) := sum_le_sum fun n _ ↦ hterm n
      _ = K * (g Y - g (N + Y)) := by rw [← mul_sum, htel]
      _ ≤ K * g Y := by gcongr; linarith
      _ = 2 * K / Real.sqrt Y := by simp only [hg]; ring
  exact le_of_tendsto' (hlim.abs) hbound

/- The part `d > Y` of `∑_{d ≤ X} ψ d ⌊X / d⌋`. -/
private theorem abs_sum_Ioc_mul_div_le {ψ : ℕ → ℝ} {K : ℝ}
    (hK : ∀ a b : ℕ, |∑ m ∈ Ioc a b, ψ m| ≤ K * Real.sqrt ((b : ℝ) - a))
    {X Y : ℕ} (hY : 1 ≤ Y) :
    |∑ d ∈ Ioc Y X, ψ d * ((X / d : ℕ) : ℝ)| ≤ 2 * K * X / Real.sqrt Y := by
  have hK0 : 0 ≤ K := by
    have h := hK 0 1
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, Real.sqrt_one, mul_one] at h
    exact (abs_nonneg _).trans h
  -- count the pairs `(a, d)` with `a d ≤ X` by `a`
  have hswap : ∑ d ∈ Ioc Y X, ψ d * ((X / d : ℕ) : ℝ) =
      ∑ a ∈ Ioc 0 X, ∑ d ∈ Ioc Y (X / a), ψ d := by
    have h1 : ∀ d ∈ Ioc Y X, ψ d * ((X / d : ℕ) : ℝ) = ∑ _a ∈ Ioc 0 (X / d), ψ d := by
      intro d _
      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm, Nat.sub_zero]
    rw [sum_congr rfl h1]
    refine sum_comm' fun d a ↦ ?_
    simp only [mem_Ioc]
    constructor
    · rintro ⟨⟨hYd, hdX⟩, ha0, haX⟩
      have hd0 : 0 < d := by omega
      refine ⟨⟨hYd, ?_⟩, ha0, haX.trans (Nat.div_le_self _ _)⟩
      rw [Nat.le_div_iff_mul_le ha0]
      rw [Nat.le_div_iff_mul_le hd0] at haX
      linarith
    · rintro ⟨⟨hYd, hdX⟩, ha0, haX⟩
      have hd0 : 0 < d := by omega
      refine ⟨⟨hYd, hdX.trans (Nat.div_le_self _ _)⟩, ha0, ?_⟩
      rw [Nat.le_div_iff_mul_le hd0]
      rw [Nat.le_div_iff_mul_le ha0] at hdX
      linarith
  rw [hswap]
  -- only `a ≤ X / Y` contributes
  have hsplit : Ioc 0 X = Ioc 0 (X / Y) ∪ Ioc (X / Y) X :=
    (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)).symm
  have hzero : ∀ a ∈ Ioc (X / Y) X, ∑ d ∈ Ioc Y (X / a), ψ d = 0 := by
    intro a ha
    rw [mem_Ioc] at ha
    have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha.1
    have : X / a < Y := by
      rw [Nat.div_lt_iff_lt_mul ha0]
      have := Nat.lt_div_mul_add (a := X) (show 0 < Y by omega)
      nlinarith [ha.1]
    rw [Ioc_eq_empty (show ¬ Y < X / a by omega), sum_empty]
  rw [hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl), sum_congr rfl hzero, sum_const_zero,
    add_zero]
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hterm : ∀ a ∈ Ioc 0 (X / Y), |∑ d ∈ Ioc Y (X / a), ψ d| ≤
      K * Real.sqrt X * (1 / Real.sqrt a) := by
    intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
    refine (hK Y (X / a)).trans ?_
    rw [mul_assoc]
    gcongr
    calc Real.sqrt (((X / a : ℕ) : ℝ) - Y) ≤ Real.sqrt ((X : ℝ) / a) := by
          apply Real.sqrt_le_sqrt
          have : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / a := Nat.cast_div_le
          linarith
      _ = Real.sqrt X * (1 / Real.sqrt a) := by
          rw [Real.sqrt_div' _ ha0.le, div_eq_mul_one_div]
  calc |∑ a ∈ Ioc 0 (X / Y), ∑ d ∈ Ioc Y (X / a), ψ d|
      ≤ ∑ a ∈ Ioc 0 (X / Y), |∑ d ∈ Ioc Y (X / a), ψ d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Ioc 0 (X / Y), K * Real.sqrt X * (1 / Real.sqrt a) := sum_le_sum hterm
    _ = K * Real.sqrt X * ∑ a ∈ Ioc 0 (X / Y), 1 / Real.sqrt a := by rw [mul_sum]
    _ ≤ K * Real.sqrt X * (2 * Real.sqrt ((X / Y : ℕ) : ℝ)) := by
        gcongr
        exact sum_inv_sqrt_le _
    _ ≤ K * Real.sqrt X * (2 * Real.sqrt ((X : ℝ) / Y)) := by
        gcongr
        exact Nat.cast_div_le
    _ = 2 * K * X / Real.sqrt Y := by
        rw [Real.sqrt_div' _ hY0.le]
        have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0
        rw [show K * Real.sqrt X * (2 * (Real.sqrt X / Real.sqrt Y)) =
          2 * K * (Real.sqrt X * Real.sqrt X) / Real.sqrt Y by ring, hsX]

/- Divisor sums of a function with small interval sums: Let `ψ : ℕ → ℝ` satisfy
`|ψ m| ≤ 1`, let its sum over every interval `(a, b]` of natural numbers be at most
`K √(b - a)` in absolute value, and let Abel's series
`∑ₙ (ψ 1 + ⋯ + ψ (n+1)) (1/(n+1) - 1/(n+2))` have sum `L`. Then for natural numbers
`1 ≤ Y ≤ X`, `X L ≤ ∑_{0 < m ≤ X} ∑_{d ∣ m} ψ d + Y + 4 K X / √Y`. -/
private theorem mul_le_sum_sum_divisors_add {ψ : ℕ → ℝ} {K L : ℝ} (hψ : ∀ m, |ψ m| ≤ 1)
    (hK : ∀ a b : ℕ, |∑ m ∈ Ioc a b, ψ m| ≤ K * Real.sqrt ((b : ℝ) - a))
    (hL : HasSum (fun n : ℕ ↦ (∑ j ∈ Icc 1 (n + 1), ψ j) *
      (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) L)
    {X Y : ℕ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    X * L ≤ ∑ m ∈ Ioc 0 X, ∑ d ∈ m.divisors, ψ d + Y + 4 * K * X / Real.sqrt Y := by
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have htail := abs_sub_sum_div_le hK hL hY
  have hlarge := abs_sum_Ioc_mul_div_le (X := X) hK hY
  -- the floor error for `d ≤ Y`
  have hfloor : |∑ d ∈ Ioc 0 Y, ψ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ))| ≤ Y := by
    have h1 : ∀ d ∈ Ioc 0 Y, |ψ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ))| ≤ 1 := by
      intro d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hlo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
      have hhi : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hd0]
        have := Nat.lt_div_mul_add (a := X) (mem_Ioc.mp hd).1
        exact_mod_cast (by nlinarith : X < (X / d + 1) * d)
      rw [abs_mul]
      have hfr : |(X : ℝ) / d - ((X / d : ℕ) : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc |ψ d| * |(X : ℝ) / d - ((X / d : ℕ) : ℝ)| ≤ 1 * 1 :=
            mul_le_mul (hψ d) hfr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |∑ d ∈ Ioc 0 Y, ψ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Ioc 0 Y, |ψ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Ioc 0 Y, (1 : ℝ) := sum_le_sum h1
      _ = Y := by simp
  -- assemble
  have hsplit : ∑ m ∈ Ioc 0 X, ∑ d ∈ m.divisors, ψ d =
      ∑ d ∈ Ioc 0 Y, ψ d * ((X / d : ℕ) : ℝ) + ∑ d ∈ Ioc Y X, ψ d * ((X / d : ℕ) : ℝ) := by
    rw [sum_sum_divisors_eq, sum_Ioc_consecutive _ (Nat.zero_le Y) hYX]
  have hXP : (X : ℝ) * ∑ d ∈ Ioc 0 Y, ψ d / d = ∑ d ∈ Ioc 0 Y, ψ d * ((X / d : ℕ) : ℝ) +
      ∑ d ∈ Ioc 0 Y, ψ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    ring
  have hXT : (X : ℝ) * (L - ∑ d ∈ Ioc 0 Y, ψ d / d) ≤ X * (2 * K / Real.sqrt Y) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans htail) hX0
  have e4 : (X : ℝ) * (2 * K / Real.sqrt Y) + 2 * K * X / Real.sqrt Y =
      4 * K * X / Real.sqrt Y := by ring
  have hl1 := neg_abs_le (∑ d ∈ Ioc Y X, ψ d * ((X / d : ℕ) : ℝ))
  have hf1 := le_abs_self (∑ d ∈ Ioc 0 Y, ψ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ)))
  nlinarith

end MathlibExt.NumberTheory.LeastSplitPrime

namespace DirichletCharacter

variable {q : ℕ} {χ : DirichletCharacter ℂ q}

/-! ## 2. An upper bound without split primes -/

/- `zetaMul χ m` is the divisor sum `∑_{d ∣ m} χ d`. -/
private theorem zetaMul_apply_eq_sum (χ : DirichletCharacter ℂ q) (m : ℕ) :
    χ.zetaMul m = ∑ d ∈ m.divisors, χ d := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  refine sum_congr rfl fun d hd ↦ ?_
  exact (χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne').symm

/- The divisor sum at a prime power `p ^ k` is `1 + χ p + ⋯ + χ p ^ k`. -/
private lemma zetaMul_prime_pow (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    χ.zetaMul (p ^ k) = ∑ i ∈ range (k + 1), χ p ^ i := by
  simp only [zetaMul_apply_eq_sum, Nat.sum_divisors_prime_pow hp, Nat.cast_pow, map_pow]

/- For `q > 0` and `χ ^ 2 = 1`, without split primes up to `X`, the divisor sum at
`0 < m ≤ X` is `0`, or `1` at a number `d s ^ 2` with `d ∣ q`. -/
private theorem zetaMul_eq_zero_or_of_le [NeZero q] (hχ : χ ^ 2 = 1) {X : ℕ}
    (hX : ∀ p : ℕ, p.Prime → p ≤ X → χ p ≠ 1) {m : ℕ} (hm : 0 < m) (hmX : m ≤ X) :
    χ.zetaMul m = 0 ∨ (χ.zetaMul m = 1 ∧ ∃ d ∈ q.divisors, ∃ s : ℕ, m = d * s ^ 2) := by
  have h1q : 1 ∈ q.divisors := Nat.one_mem_divisors.mpr (NeZero.ne q)
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    right
    exact ⟨χ.isMultiplicative_zetaMul.map_one, 1, h1q, 1, by ring⟩
  | prime_pow p n hp hn =>
    have hp' : p.Prime := hp
    have hpX : p ≤ X := (Nat.le_self_pow hn.ne' p).trans hmX
    rw [zetaMul_prime_pow χ hp' n]
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
    · -- `χ p = 0`, so `p ∣ q`
      have hpq : p ∣ q := by
        by_contra hpq
        have hu : IsUnit (p : ZMod q) :=
          (ZMod.isUnit_iff_coprime p q).mpr ((Nat.Prime.coprime_iff_not_dvd hp').mpr hpq)
        exact (hu.map χ).ne_zero h
      right
      refine ⟨by simp [Finset.sum_range_succ', h], ?_⟩
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · exact ⟨1, h1q, p ^ k, by rw [hk]; ring⟩
      · exact ⟨p, Nat.mem_divisors.mpr ⟨hpq, NeZero.ne q⟩, p ^ k, by rw [hk]; ring⟩
    · exact absurd h (hX p hp' hpX)
    · rw [h, neg_one_geom_sum]
      by_cases he : _root_.Even (n + 1)
      · left
        simp [he]
      · right
        simp only [he, ↓reduceIte, true_and]
        obtain ⟨k, hk⟩ : _root_.Even n := by
          rw [Nat.even_add_one, not_not] at he
          exact he
        exact ⟨1, h1q, p ^ k, by rw [hk]; ring⟩
  | coprime a b ha hb hab iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have haX : a ≤ X := le_trans (Nat.le_mul_of_pos_right a hb0) hmX
    have hbX : b ≤ X := le_trans (Nat.le_mul_of_pos_left b ha0) hmX
    rw [χ.isMultiplicative_zetaMul.map_mul_of_coprime hab]
    rcases iha ha0 haX with h1 | ⟨h1, d₁, hd₁, s₁, hs₁⟩
    · left
      rw [h1, zero_mul]
    rcases ihb hb0 hbX with h2 | ⟨h2, d₂, hd₂, s₂, hs₂⟩
    · left
      rw [h2, mul_zero]
    right
    refine ⟨by rw [h1, h2, one_mul], d₁ * d₂, ?_, s₁ * s₂, by rw [hs₁, hs₂]; ring⟩
    have hcop : d₁.Coprime d₂ := by
      have h' := hab
      rw [hs₁, hs₂] at h'
      exact Nat.Coprime.coprime_dvd_left (dvd_mul_right d₁ _)
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right d₂ _) h')
    exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_divisors hd₁)
      (Nat.dvd_of_mem_divisors hd₂), NeZero.ne q⟩

/- The positive integers `d s ^ 2 ≤ X` with `d ∈ q.divisors` number at most `τ(q) √X`. -/
open Classical in
private theorem card_filter_exists_mul_sq_le (q X : ℕ) :
    (((Ioc 0 X).filter fun m ↦ ∃ d ∈ q.divisors, ∃ s : ℕ, m = d * s ^ 2).card : ℝ) ≤
      q.divisors.card * Real.sqrt X := by
  have hsub : ((Ioc 0 X).filter fun m ↦ ∃ d ∈ q.divisors, ∃ s : ℕ, m = d * s ^ 2) ⊆
      (q.divisors ×ˢ Icc 1 (Nat.sqrt X)).image fun x ↦ x.1 * x.2 ^ 2 := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    obtain ⟨⟨hm0, hmX⟩, d, hd, s, rfl⟩ := hm
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · simp [h] at hm0
      · exact h
    refine mem_image.mpr ⟨(d, s), mem_product.mpr ⟨hd, mem_Icc.mpr ⟨hs0, ?_⟩⟩, rfl⟩
    rw [Nat.le_sqrt']
    calc s ^ 2 ≤ d * s ^ 2 := Nat.le_mul_of_pos_left _ hd0
      _ ≤ X := hmX
  calc (((Ioc 0 X).filter fun m ↦ ∃ d ∈ q.divisors, ∃ s : ℕ, m = d * s ^ 2).card : ℝ)
      ≤ ((q.divisors ×ˢ Icc 1 (Nat.sqrt X)).image fun x ↦ x.1 * x.2 ^ 2).card := by
        exact_mod_cast card_le_card hsub
    _ ≤ (q.divisors ×ˢ Icc 1 (Nat.sqrt X)).card := by exact_mod_cast card_image_le
    _ = q.divisors.card * (Nat.sqrt X : ℝ) := by
        rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
        push_cast
        ring
    _ ≤ q.divisors.card * Real.sqrt X := by
        gcongr
        exact Real.nat_sqrt_le_real_sqrt

/- Divisor sums of a quadratic character without small split primes: Let `χ` be a
Dirichlet character modulo `q > 0` with `χ ^ 2 = 1`, and let `X` be a natural number such that
`χ p ≠ 1` for every prime `p ≤ X`. Then the real parts of `zetaMul χ m = ∑_{d ∣ m} χ d` over
`0 < m ≤ X` add up to at most `τ(q) √X`, where `τ(q)` is the number of divisors of `q`. -/
private theorem sum_re_zetaMul_le [NeZero q] (hχ : χ ^ 2 = 1) {X : ℕ}
    (hX : ∀ p : ℕ, p.Prime → p ≤ X → χ p ≠ 1) :
    ∑ m ∈ Ioc 0 X, (χ.zetaMul m).re ≤ q.divisors.card * Real.sqrt X := by
  classical
  refine le_trans ?_ (card_filter_exists_mul_sq_le q X)
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun m hm ↦ ?_
  obtain ⟨hm0, hmX⟩ := mem_Ioc.mp hm
  rcases zetaMul_eq_zero_or_of_le hχ hX hm0 hmX with h | ⟨h, hd⟩
  · rw [h, Complex.zero_re]
    split_ifs <;> simp
  · rw [h, Complex.one_re]
    simp only [hd, ↓reduceIte, Nat.cast_one, le_refl]


/-! ## 3. The comparison -/

/- The exponent count, with `t = q ^ (1/256)`: the main term `t ^ 111` beats the error terms
`t ^ 110`, `t ^ 104` and `t ^ 57`. -/
private theorem eventually_bookkeeping {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, C * t * t ^ 56 + t ^ 104 + 8 * t ^ 110 < (t ^ 112 - 1) * (c / t) ∧
      C * t * t ^ 56 < t ^ 112 - 1 := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop ((C + 9 + c) / c),
    eventually_gt_atTop (C + 1)] with t h1 h2 h3
  have ht0 : 0 < t := by linarith
  have hA : 1 ≤ t ^ 110 := one_le_pow₀ h1
  have h57 : t ^ 57 ≤ t ^ 110 := pow_le_pow_right₀ h1 (by norm_num)
  have h104 : t ^ 104 ≤ t ^ 110 := pow_le_pow_right₀ h1 (by norm_num)
  have h55 : t ≤ t ^ 55 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 55 by norm_num)
  have hct : C + 9 + c < c * t := by rwa [div_lt_iff₀ hc, mul_comm] at h2
  have hct' := mul_lt_mul_of_pos_right hct (by positivity : (0 : ℝ) < t ^ 110)
  have hcdiv : c / t ≤ c := div_le_self hc.le h1
  have hCB : C * t ^ 57 ≤ C * t ^ 110 := mul_le_mul_of_nonneg_left h57 hC.le
  constructor
  · have e1 : C * t * t ^ 56 = C * t ^ 57 := by ring
    have e2 : (t ^ 112 - 1) * (c / t) = c * t * t ^ 110 - c / t := by
      field_simp
    rw [e1, e2]
    nlinarith
  · have e1 : C * t * t ^ 56 = C * t ^ 57 := by ring
    have e3 : t ^ 112 = t ^ 55 * t ^ 57 := by ring
    have h57' : 1 ≤ t ^ 57 := one_le_pow₀ h1
    rw [e1, e3]
    nlinarith

/-- **A small split prime for every quadratic character.** For all sufficiently large `q`,
every complex Dirichlet character `χ` modulo `q` with `χ ^ 2 = 1`, the trivial character
included, satisfies `χ p = 1` for some prime `p ≤ q ^ (7/16)`. -/
public theorem eventually_exists_prime_le_rpow_apply_eq_one :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ (q : ℝ) ^ (7 / 16 : ℝ) ∧ χ p = 1 := by
  obtain ⟨c, hc, hsiegel⟩ :=
    exists_mul_rpow_le_LFunction_apply_one (by norm_num : (0 : ℝ) < 1 / 256)
  obtain ⟨C, hC, hdiv⟩ :=
    MetaMathlibExt.exists_card_divisors_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 256)
  have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 / 256 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 256)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_norm_sum_Ioc_le (by norm_num : (0 : ℝ) < 1 / 128),
    ht.eventually (eventually_bookkeeping hc hC), ht.eventually_ge_atTop 2] with q hB hbk ht2
  intro _ χ hχ
  by_contra! hno
  set t : ℝ := (q : ℝ) ^ (1 / 256 : ℝ) with ht_def
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hpow (k : ℕ) : (q : ℝ) ^ ((k : ℝ) / 256) = t ^ k := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
    ring_nf
  -- the two lengths
  set X : ℕ := ⌊t ^ 112⌋₊ with hX_def
  set Y : ℕ := ⌊t ^ 104⌋₊ with hY_def
  have hXle : (X : ℝ) ≤ t ^ 112 := Nat.floor_le (by positivity)
  have hXge : t ^ 112 - 1 ≤ X := by
    have := Nat.lt_floor_add_one (t ^ 112)
    rw [← hX_def] at this
    linarith
  have hYle : (Y : ℝ) ≤ t ^ 104 := Nat.floor_le (by positivity)
  have hYge : t ^ 104 - 1 ≤ Y := by
    have := Nat.lt_floor_add_one (t ^ 104)
    rw [← hY_def] at this
    linarith
  have hY1 : 1 ≤ Y := Nat.one_le_floor_iff _ |>.mpr (one_le_pow₀ ht1)
  have hYX : Y ≤ X := Nat.floor_le_floor (pow_le_pow_right₀ ht1 (by norm_num))
  -- no split prime up to `X`
  have hnoX : ∀ p : ℕ, p.Prime → p ≤ X → χ p ≠ 1 := by
    intro p hp hpX
    apply hno p hp
    calc (p : ℝ) ≤ X := by exact_mod_cast hpX
      _ ≤ t ^ 112 := hXle
      _ = (q : ℝ) ^ (7 / 16 : ℝ) := by
        rw [← hpow 112]
        norm_num
  -- the support bound, in powers of `t`
  have hsupp : ∑ m ∈ Ioc 0 X, (χ.zetaMul m).re ≤ C * t * t ^ 56 := by
    refine (sum_re_zetaMul_le hχ hnoX).trans ?_
    have hτ : (q.divisors.card : ℝ) ≤ C * t := by
      have := hdiv q
      rwa [show ((q : ℝ) ^ (1 / 256 : ℝ)) = t from rfl] at this
    have hsq : Real.sqrt X ≤ t ^ 56 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc (X : ℝ) ≤ t ^ 112 := hXle
        _ = (t ^ 56) ^ 2 := by ring
    exact mul_le_mul hτ hsq (Real.sqrt_nonneg _) (by positivity)
  by_cases h1 : χ = 1
  · -- the trivial character: every divisor sum is at least `1`
    have hlow : (X : ℝ) ≤ ∑ m ∈ Ioc 0 X, (χ.zetaMul m).re := by
      have hm : ∀ m ∈ Ioc 0 X, (1 : ℝ) ≤ (χ.zetaMul m).re := by
        intro m hm
        rw [zetaMul_apply_eq_sum, Complex.re_sum,
          ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr (mem_Ioc.mp hm).1.ne')]
        have hrest : 0 ≤ ∑ x ∈ m.divisors.erase 1, (χ x).re := by
          refine sum_nonneg fun d _ ↦ ?_
          rw [h1]
          by_cases hd : IsUnit (d : ZMod q)
          · simp [MulChar.one_apply hd]
          · simp [MulChar.map_nonunit _ hd]
        simp only [Nat.cast_one, map_one, Complex.one_re]
        linarith
      simpa using Finset.card_nsmul_le_sum _ _ 1 hm
    have := hbk.2
    linarith
  · -- a nonprincipal character: Burgess, Abel's series and Siegel
    set ψ : ℕ → ℝ := fun m ↦ (χ m).re with hψ_def
    have hψ : ∀ m, |ψ m| ≤ 1 := fun m ↦ (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    have hK : ∀ a b : ℕ, |∑ m ∈ Ioc a b, ψ m| ≤ t ^ 50 * Real.sqrt ((b : ℝ) - a) := by
      intro a b
      have h := hB χ h1 a b
      rw [show (3 / 16 + 1 / 128 : ℝ) = (50 : ℕ) / 256 by norm_num, hpow] at h
      calc |∑ m ∈ Ioc a b, ψ m| = |(∑ m ∈ Ioc a b, χ m).re| := by
            simp [hψ_def, Complex.re_sum]
        _ ≤ ‖∑ m ∈ Ioc a b, χ m‖ := Complex.abs_re_le_norm _
        _ ≤ _ := h
    have hL : HasSum (fun n : ℕ ↦ (∑ j ∈ Icc 1 (n + 1), ψ j) *
        (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) (χ.LFunction 1).re := by
      have h := Complex.hasSum_re
        (MathlibExt.NumberTheory.dirichlet_abel_series χ h1 1 (by norm_num))
      convert h using 2 with n
      rw [Complex.cpow_neg_one, Complex.cpow_neg_one,
        show ((((n + 1 : ℕ) : ℂ))⁻¹ - (((n + 2 : ℕ) : ℂ))⁻¹) =
          (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) by push_cast; ring,
        Complex.re_mul_ofReal, Complex.re_sum]
    obtain ⟨-, hsieg⟩ := hsiegel q χ h1 hχ
    have hLlow : c / t ≤ (χ.LFunction 1).re := by
      refine le_trans (le_of_eq ?_) hsieg
      rw [Real.rpow_neg hq0, ← ht_def, div_eq_mul_inv]
    have hmain := MathlibExt.NumberTheory.LeastSplitPrime.mul_le_sum_sum_divisors_add hψ hK hL
      hY1 hYX
    have hsum : ∑ m ∈ Ioc 0 X, ∑ d ∈ m.divisors, ψ d = ∑ m ∈ Ioc 0 X, (χ.zetaMul m).re := by
      refine sum_congr rfl fun m _ ↦ ?_
      rw [zetaMul_apply_eq_sum, Complex.re_sum]
    rw [hsum] at hmain
    -- the error term `4 K X / √Y ≤ 8 t ^ 110`
    have hsqY : t ^ 52 / 2 ≤ Real.sqrt Y := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : (4 : ℝ) ≤ t ^ 104 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht2 2
          _ ≤ t ^ 104 := pow_le_pow_right₀ ht1 (by norm_num)
      nlinarith
    have herr : 4 * t ^ 50 * X / Real.sqrt Y ≤ 8 * t ^ 110 := by
      rw [div_le_iff₀ (by positivity)]
      calc 4 * t ^ 50 * X ≤ 4 * t ^ 50 * t ^ 112 := by gcongr
        _ = 8 * t ^ 110 * (t ^ 52 / 2) := by ring
        _ ≤ 8 * t ^ 110 * Real.sqrt Y := by gcongr
    have hXL : (t ^ 112 - 1) * (c / t) ≤ X * (χ.LFunction 1).re :=
      mul_le_mul hXge hLlow (by positivity) (by positivity)
    have := hbk.1
    linarith

end DirichletCharacter

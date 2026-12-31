/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 5

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch5

namespace Entry10bEuleriansymmetry

open scoped BigOperators
open Finset PowerSeries

noncomputable section

/-- **Even-index Euler numbers.** The integers $E_0, E_2, E_4, \dots$ defined recursively by
$E_0 = 1$ and $E_{2m} = -\sum_{k=0}^{m-1} \binom{2m}{2k} E_{2k}$ for $m \ge 1$; equivalently,
$\sum_{k=0}^{m} \binom{2m}{2k} E_{2k}$ is $1$ for $m = 0$ and $0$ for $m \ge 1$. The value at
$n$ is $E_{2n}$.

The first values are $E_0 = 1$, $E_2 = -1$, $E_4 = 5$, $E_6 = -61$; the absolute values are the
secant numbers. -/
def chapter5EulerEven (n : ℕ) : ℤ :=
  Nat.strongRec (motive := fun _ => ℤ)
    (fun m previous =>
      if m = 0 then 1
      else -∑ k : Fin m,
        (Nat.choose (2 * m) (2 * k.val) : ℤ) * previous k.val k.isLt) n

/-- **The initial even-index Euler number.** $E_0 = 1$. -/
theorem chapter5EulerEven_zero : chapter5EulerEven 0 = 1 := by
  unfold chapter5EulerEven
  rw [Nat.strongRec_eq]
  simp

/-- **Recursion for the even-index Euler numbers.** For every natural number $m \ge 1$,
$E_{2m} = -\sum_{k=0}^{m-1} \binom{2m}{2k} E_{2k}$. -/
theorem chapter5EulerEven_step (m : ℕ) (hm : m ≠ 0) :
    chapter5EulerEven m =
      -∑ k : Fin m, (Nat.choose (2 * m) (2 * k.val) : ℤ) * chapter5EulerEven k.val := by
  conv_lhs => unfold chapter5EulerEven; rw [Nat.strongRec_eq]
  simp only [hm, ↓reduceIte]
  rfl

/-- **Binomial recurrence for the even-index Euler numbers.** For every natural number $m$,
$\sum_{k=0}^{m} \binom{2m}{2k} E_{2k}$ is $1$ if $m = 0$ and $0$ if $m \ge 1$. -/
theorem chapter5EulerEven_recurrence (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      ((Nat.choose (2 * m) (2 * k) : ℕ) : ℤ) * chapter5EulerEven k =
      if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [chapter5EulerEven_zero]
  · rw [ite_eq_right hm, sum_range_succ, chapter5EulerEven_step m hm, Nat.choose_self,
      Fin.sum_univ_eq_sum_range fun k => ((2 * m).choose (2 * k) : ℤ) * chapter5EulerEven k]
    simp

def eulerEGF : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 1 then 0
    else (((chapter5EulerEven (n / 2) : ℤ) : ℚ) / (n.factorial : ℚ))

def coshPS : PowerSeries ℚ :=
  (PowerSeries.exp ℚ + (PowerSeries.rescale (-1)) (PowerSeries.exp ℚ)) *
    PowerSeries.C (2⁻¹ : ℚ)

theorem coeff_eulerEGF (n : ℕ) :
    PowerSeries.coeff n eulerEGF =
      if n % 2 = 1 then 0
      else (((chapter5EulerEven (n / 2) : ℤ) : ℚ) / (n.factorial : ℚ)) := by
  simp [eulerEGF, PowerSeries.coeff_mk]

theorem coeff_coshPS (n : ℕ) :
    PowerSeries.coeff n coshPS =
      (if n % 2 = 0 then (1 : ℚ) / (n.factorial : ℚ) else 0) := by
  unfold coshPS
  rw [coeff_mul_C, map_add, coeff_rescale, coeff_exp]
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn.neg_one_pow, Nat.even_iff.1 hn]
    ring
  · simp [hn.neg_one_pow, Nat.odd_iff.1 hn]

/-- The even power series with coefficient `a j / (2 j)!` at `x ^ (2 j)`. -/
private def evenEGF (a : ℕ → ℚ) : PowerSeries ℚ :=
  expand 2 two_ne_zero (PowerSeries.mk fun j => a j / (2 * j).factorial)

/-- The product of `evenEGF a` and `evenEGF b` is `evenEGF` of the convolution
`∑ j ≤ m, (2 m).choose (2 j) * a j * b (m - j)`. -/
private theorem evenEGF_mul (a b : ℕ → ℚ) :
    evenEGF a * evenEGF b =
      evenEGF fun m => ∑ j ∈ range (m + 1), ((2 * m).choose (2 * j) : ℚ) * a j * b (m - j) := by
  unfold evenEGF
  rw [← map_mul]
  congr 1
  ext m
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := mem_range_succ_iff.1 hj
  rw [coeff_mk, coeff_mk, Nat.cast_choose ℚ (by omega : 2 * j ≤ 2 * m), ← Nat.mul_sub]
  field_simp

/-- `eulerEGF` is the even power series with coefficient `chapter5EulerEven j / (2 j)!` at
`x ^ (2 j)`. -/
private theorem eulerEGF_eq : eulerEGF = evenEGF fun j => chapter5EulerEven j := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp [coeff_eulerEGF, evenEGF, coeff_expand]

theorem euler_cosh : eulerEGF * coshPS = 1 := by
  have hcosh : coshPS = evenEGF fun _ => 1 := by
    ext n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp [coeff_coshPS, evenEGF, coeff_expand]
  have hE (m : ℕ) := congrArg (Int.cast (R := ℚ)) (chapter5EulerEven_recurrence m)
  push_cast at hE
  rw [eulerEGF_eq, hcosh, evenEGF_mul]
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm <;> simp [evenEGF, coeff_one, *]
  · simp [evenEGF, coeff_expand, coeff_one]

/-- `(1 / cosh x) * (e ^ (2 x) + 1) = 2 e ^ x`, where `1 / cosh x` is `eulerEGF`. -/
private theorem eulerEGF_mul_exp : eulerEGF * (exp ℚ ^ 2 + 1) = 2 * exp ℚ := by
  have h : C (2⁻¹ : ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have h1 : eulerEGF * ((exp ℚ + rescale (-1) (exp ℚ)) * C 2⁻¹) = 1 := euler_cosh
  have h2 : exp ℚ * rescale (-1) (exp ℚ) = 1 := exp_mul_exp_neg_eq_one
  linear_combination 2 * exp ℚ * h1 - eulerEGF * exp ℚ * (exp ℚ + rescale (-1) (exp ℚ)) * h -
    eulerEGF * h2

/-- `x tanh x = x + B (4 x) - B (2 x)`, with `tanh x` written as `e ^ x / cosh x - 1` and `B` the
exponential generating function of the Bernoulli numbers. -/
private theorem X_mul_tanh : X * (eulerEGF * exp ℚ - 1) =
    X + rescale 4 (bernoulliPowerSeries ℚ) - rescale 2 (bernoulliPowerSeries ℚ) := by
  have hB (k : ℕ) : rescale (k : ℚ) (bernoulliPowerSeries ℚ) * (exp ℚ ^ k - 1) =
      (k : PowerSeries ℚ) * X := by
    simpa [← exp_pow_eq_rescale_exp, rescale_X] using
      congrArg (rescale (k : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  have h4 := hB 4
  have h2 := hB 2
  push_cast at h4 h2
  have h0 : exp ℚ ^ 4 - 1 ≠ 0 := fun hz => by
    simpa [hz, coeff_X] using congrArg (coeff 1) h4
  refine mul_right_cancel₀ h0 ?_
  linear_combination X * exp ℚ * (exp ℚ ^ 2 - 1) * eulerEGF_mul_exp - h4 + (exp ℚ ^ 2 + 1) * h2

/-- The derivative of `tanh x`, written as `e ^ x / cosh x - 1`, is `1 / cosh x ^ 2`. -/
private theorem derivative_tanh : derivative (eulerEGF * exp ℚ - 1) = eulerEGF ^ 2 := by
  have h := eulerEGF_mul_exp
  have h' := congrArg derivative h
  simp [sq, two_mul, derivative_exp] at h'
  have h0 : exp ℚ ^ 2 + 1 ≠ 0 := fun hz => by simpa using congrArg constantCoeff hz
  refine mul_right_cancel₀ h0 ?_
  rw [map_sub, Derivation.leibniz, derivative_exp, derivative_one, smul_eq_mul, smul_eq_mul]
  linear_combination exp ℚ * h' - (eulerEGF + exp ℚ) * h

/-- **Bernoulli numbers as a convolution of even-index Euler numbers.** For every natural number
$n$, $2^{2n} (2^{2n} - 1) B_{2n} = 2n \sum_{k=0}^{n-1} \binom{2n-2}{2k} E_{2k} E_{2n-2k-2}$, where
$B_m$ are the Bernoulli numbers and $E_{2k}$ are the even-index Euler numbers.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 5.
-/
theorem ramanujan_part1_ch5_entry10b_euleriansymmetry (n : ℕ) :
    (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) * bernoulli (2 * n) =
      ((2 * n : ℕ) : ℚ) *
        ∑ k ∈ range n,
          (Nat.choose (2 * n - 2) (2 * k) : ℚ) *
            (chapter5EulerEven k : ℚ) *
              (chapter5EulerEven (n - k - 1) : ℚ) := by
  cases n with
  | zero => simp
  | succ m =>
    -- compare the coefficients of `x ^ (2 m)` in `tanh' = 1 / cosh ^ 2`
    have h := congrArg (coeff (2 * m)) derivative_tanh
    rw [coeff_derivative, ← coeff_succ_X_mul, X_mul_tanh, sq, eulerEGF_eq, evenEGF_mul] at h
    simp [evenEGF, bernoulliPowerSeries, coeff_X, Nat.factorial_succ] at h
    field_simp at h
    have h4 : (4 : ℚ) ^ (2 * m + 2) = 2 ^ (2 * m + 2) * 2 ^ (2 * m + 2) := by norm_num [← mul_pow]
    simp only [Nat.mul_add_one, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_sub_add_right]
    push_cast
    linear_combination h - bernoulli (2 * m + 2) * h4

end
end Entry10bEuleriansymmetry
end MathlibExt.Analysis.Ramanujan.Part1Ch5
end

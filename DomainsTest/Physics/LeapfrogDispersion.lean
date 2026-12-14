/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.LeapfrogDispersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.LeapfrogDispersion`

Covers `leapfrog_dispersion` with a concrete positive nonzero instance and a genuine negative
boundary test at the stability limit $\omega h = 2$.
-/

namespace DomainsTest.Physics.LeapfrogDispersion

open Real Set WantedExt.Physics

/-- Concrete leapfrog trajectory for $\omega = 1$, $h = 1$, $x_0 = 1$, $v_0 = -1/2$. -/
private noncomputable def toyStep : ℕ → ℝ × ℝ
  | 0 => (1, -1 / 2)
  | n + 1 =>
    let p := toyStep n
    let x' := p.1 + 1 * p.2
    (x', p.2 - 1 * 1 ^ 2 * x')

/-- Positive nonzero test of `leapfrog_dispersion` at $\omega = 1$, $h = 1$ ($\omega h = 1 < 2$,
$\theta = 2 \arcsin(1/2) = \pi / 3$, $\cos \theta = 1 / 2$). -/
example :
    let θ : ℝ := 2 * arcsin (1 * 1 / 2)
    (θ ∈ Ioo 0 π ∧ cos θ = 1 - 1 ^ 2 * 1 ^ 2 / 2 ∧
      ∃ A φ : ℝ, ∀ n : ℕ, (toyStep n).1 = A * cos (n * θ + φ)) ∧
    (1 : ℝ) < θ / 1 := by
  have h := leapfrog_dispersion (ω := 1) (h := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun n => (toyStep n).1) (fun n => (toyStep n).2)
    (fun n => rfl) (fun n => rfl)
  exact ⟨h.1, h.2.1⟩

/-- Concrete check that the global phase-advance bound from `leapfrog_dispersion` gives a
strictly positive RHS at $\omega' = 1$, $h' = 1$, $N = 10$. -/
example : ∃ C : ℝ,
    |(2 * arcsin (1 * 1 / 2) / 1 - 1) * ((10 : ℕ) * 1) - 1 ^ 3 * 1 ^ 2 * ((10 : ℕ) * 1) / 24| ≤
      C * 1 ^ 5 * 1 ^ 4 * ((10 : ℕ) * 1) := by
  have h := leapfrog_dispersion (ω := 1) (h := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun n => (toyStep n).1) (fun n => (toyStep n).2)
    (fun n => rfl) (fun n => rfl)
  obtain ⟨C, hC⟩ := h.2.2.2
  exact ⟨C, hC 1 1 10 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Genuine negative boundary test: dropping only `hωh : ω * h < 2` at the stability threshold
$\omega = 1$, $h = 2$ ($\omega h = 2$) causes linear secular growth $x_n = (-1)^{n+1} \cdot 2n$,
so no bounded oscillatory representation $x_n = A \cos(n \theta + \varphi)$ exists. -/
example :
    let x : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 1) * (2 * n)
    let v : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * (2 * n + 1)
    (∀ n, x (n + 1) = x n + 2 * v n) ∧
    (∀ n, v (n + 1) = v n - 2 * 1 ^ 2 * x (n + 1)) ∧
    ¬ ∃ A φ : ℝ, ∀ n : ℕ, x n = A * cos (n * (2 * arcsin (1 * 2 / 2)) + φ) := by
  intro x v
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [x, v, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  · intro n
    simp only [x, v, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  · rintro ⟨A, φ, hAφ⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (|A| / 2)
    have h1 := hAφ N
    have hbd : |x N| ≤ |A| := by
      rw [h1, abs_mul]
      calc |A| * |cos (↑N * (2 * arcsin (1 * 2 / 2)) + φ)|
          ≤ |A| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg A)
        _ = |A| := mul_one _
    have hxN : |x N| = 2 * (N : ℝ) := by
      simp only [x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
    linarith

end DomainsTest.Physics.LeapfrogDispersion

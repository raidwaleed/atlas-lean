/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The equation `x^x y^y = z^z` (Erdős Problem 674)

Erdős Problem 674 asks whether there are integer solutions to `x^x y^y = z^z` with `x, y, z > 1`.
This file proves that there are infinitely many (`selfPowerEquationInfinitelyManySolutions_holds`).

For `n ≥ 2` put `N = 2 ^ n`, `b = N - 1`, `E = 2 N (b - n)` and `C = 2 ^ E * b ^ (2 b)`. Then
`x = C N ^ 2`, `y = C b ^ 2` and `z = 2 C N b` solve the equation: each of the three numbers is a
power of `2` times a power of `b`, and in this form `x^x y^y` and `z^z` have the same exponent of
`2` and the same exponent of `b`. For `n = 2` this is `x = 2^12 3^6`, `y = 2^8 3^8`, `z = 2^11 3^7`.

Source: T. F. Bloom, Erdős Problems, Problem #674, https://www.erdosproblems.com/674 (status PROVED
(LEAN)). UnsolvedMath record UM-30006978 (`EP-674`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The statement is the stronger fact recorded on the problem page, that there are infinitely many
solutions: a single solution is a finite check of the explicit example. Compared with the
formal-conjectures statement `ErdosProblems/674.lean` (the module states
`erdos_674.variants.infinite`; no code imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SelfPowerEquationErdosProblem674Wanted

/-- Erdős Problem 674: the equation `x^x y^y = z^z` has infinitely many solutions in integers
`x, y, z > 1` (in particular at least one). -/
def selfPowerEquationInfinitelyManySolutions : Prop :=
  {t : ℕ × ℕ × ℕ | 1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2 ∧
    t.1 ^ t.1 * t.2.1 ^ t.2.1 = t.2.2 ^ t.2.2}.Infinite

-- The solution attached to `n` and `k` with `2 ^ n = n + k + 1`; here `b = n + k`.
private lemma selfPower_solution {n k : ℕ} (h : 2 ^ n = n + k + 1) :
    let C := 2 ^ (2 * (n + k + 1) * k) * (n + k) ^ (2 * (n + k))
    let x := C * (n + k + 1) ^ 2
    let y := C * (n + k) ^ 2
    let z := C * (2 * (n + k + 1) * (n + k))
    x ^ x * y ^ y = z ^ z := by
  intro C x y z
  -- The three numbers as products of powers of `2` and `b`.
  have hx : x = 2 ^ (2 * (n + k + 1) * k + 2 * n) * (n + k) ^ (2 * (n + k)) := by
    simp only [x, C]
    rw [← h, pow_add, pow_mul' 2 2 n]
    ring
  have hy : y = 2 ^ (2 * (n + k + 1) * k) * (n + k) ^ (2 * (n + k) + 2) := by
    simp only [y, C]
    rw [pow_add]
    ring
  have hz : z = 2 ^ (2 * (n + k + 1) * k + n + 1) * (n + k) ^ (2 * (n + k) + 1) := by
    simp only [z, C]
    rw [pow_succ, pow_add 2, h]
    ring
  have hpow (α β m : ℕ) : (2 ^ α * (n + k) ^ β) ^ m = 2 ^ (α * m) * (n + k) ^ (β * m) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  -- The exponents of `2` and of `b` agree.
  have h₂ : (2 * (n + k + 1) * k + 2 * n) * x + 2 * (n + k + 1) * k * y =
      (2 * (n + k + 1) * k + n + 1) * z := by
    simp only [x, y, z]
    ring
  have hb : 2 * (n + k) * x + (2 * (n + k) + 2) * y = (2 * (n + k) + 1) * z := by
    simp only [x, y, z]
    ring
  calc x ^ x * y ^ y = 2 ^ ((2 * (n + k + 1) * k + 2 * n) * x + 2 * (n + k + 1) * k * y) *
        (n + k) ^ (2 * (n + k) * x + (2 * (n + k) + 2) * y) := by
        conv_lhs => rw [show x ^ x = _ from congrArg (· ^ x) hx, show y ^ y = _ from
          congrArg (· ^ y) hy]
        rw [hpow, hpow, pow_add, pow_add]
        ring
    _ = z ^ z := by
        rw [h₂, hb, ← hpow]
        exact (congrArg (· ^ z) hz).symm

/--
Resolved true: there are infinitely many solutions, for example `x = 2¹² 3⁶`, `y = 2⁸ 3⁸`, `z = 2¹¹
3⁷`, and more generally Ko's family with `a = 2^{n+1}`, `b = 2^n - 1`: `x = 2^{a(b-n)} b^{2b}
2^{2n}`, `y = 2^{a(b-n)} b^{2b} b²`, `z = 2^{a(b-n)} b^{2b} 2^{n+1} b` (`n ≥ 2`); Ko proved there
are none with `gcd(x, y) = 1`. erdosproblems.com/674 lists the problem as proved. Source: T. F.
Bloom, Erdős Problems, Problem #674, https://www.erdosproblems.com/674 (status PROVED (LEAN));
resolution: C. Ko, Note on the Diophantine equation x^x y^y = z^z, J. Chinese Math. Soc. 2 (1940),
205-207, erdosproblems.com/674: there are infinitely many solutions, e.g. x = 2¹² 3⁶, y = 2⁸ 3⁸, z =
2¹¹ 3⁷, and Ko's family x = 2^{a(b-n)} b^{2b} 2^{2n}, y = 2^{a(b-n)} b^{2b} b², z = 2^{a(b-n)}
b^{2b} 2^{n+1} b with a = 2^{n+1}, b = 2^n - 1, https://www.erdosproblems.com/674.
-/
theorem selfPowerEquationInfinitelyManySolutions_holds :
    selfPowerEquationInfinitelyManySolutions := by
  refine Set.Infinite.of_image Prod.fst (Set.infinite_of_forall_exists_gt fun m ↦ ?_)
  -- Take `n = m + 2`; then `x` is at least `2 ^ n`.
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (m + 2) = m + 2 + k + 1 :=
    ⟨2 ^ (m + 2) - (m + 2 + 1), by have := Nat.lt_two_pow_self (n := m + 2); omega⟩
  have hC : 0 < 2 ^ (2 * (m + 2 + k + 1) * k) * (m + 2 + k) ^ (2 * (m + 2 + k)) := by positivity
  refine ⟨_, ⟨(_, _, _), ⟨?_, ?_, ?_, selfPower_solution hk⟩, rfl⟩, ?_⟩
  all_goals dsimp only
  · nlinarith [Nat.mul_le_mul hC (le_refl ((m + 2 + k + 1) ^ 2))]
  · nlinarith [Nat.mul_le_mul hC (le_refl ((m + 2 + k) ^ 2))]
  · nlinarith [Nat.mul_le_mul hC (le_refl (2 * (m + 2 + k + 1) * (m + 2 + k)))]
  · nlinarith [Nat.mul_le_mul hC (le_refl ((m + 2 + k + 1) ^ 2))]

end MathlibExt.NumberTheory.SelfPowerEquationErdosProblem674Wanted

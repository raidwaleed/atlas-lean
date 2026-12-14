/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DelannoyConstructions
import Mathlib.Tactic.Ring

/-! # Relationship Identities for Lower Generalized Delannoy Numbers

For $k \ge 1$ and $m, n \ge k$, the lower generalized Delannoy numbers satisfy the scaling
duality $D_k(m, n) = 2^k D^k(n - k, m - k)$ relative to the upper generalized Delannoy numbers
$D^k$. Substituting this identity into the four sum and difference recurrences for $D^k$
yields Theorem 7 of Edwards and Griffiths (2024):
- $D_k(m, n) + D_k(m, n + 1) = 2 D_{k-1}(m, n)$,
- $D_k(m, n) + D_k(m + 1, n) = D_{k+1}(m + 1, n + 1)$,
- $D_k(m, n + 1) - D_k(m, n) = 2 D_{k-1}(m - 1, n)$,
- $D_k(m + 1, n) - D_k(m, n) = D_{k+1}(m + 1, n)$ for $k < n$.

Source: Steven Edwards and William Griffiths, *Delannoy Constructions*, Journal of Integer
Sequences 27 (2024), Article 24.1.8, Theorem 7.
-/

set_option autoImplicit false

namespace MetaMathlibExt

namespace DelannoyConstructions

@[expose] public section

open Finset

private lemma genDelannoyLower_eq_two_pow_mul_upper (k m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    genDelannoyLower k m n = 2 ^ k * genDelannoyUpper k (n - k) (m - k) := by
  rw [genDelannoyLower_eq_sum_two_pow k m n hm hn,
    genDelannoyUpper_eq_sum_two_pow k (n - k) (m - k), Finset.mul_sum,
    Nat.sub_add_cancel hn, min_comm (n - k) (m - k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- The four relationship identities for `D_k` (`k ≥ 1`, `m, n ≥ k`):
`D_k(m, n) + D_k(m, n + 1) = 2 D_(k-1)(m, n)`, `D_k(m, n) + D_k(m + 1, n) = D_(k+1)(m + 1, n + 1)`,
`D_k(m, n + 1) - D_k(m, n) = 2 D_(k-1)(m - 1, n)`, `D_k(m + 1, n) - D_k(m, n) = D_(k+1)(m + 1, n)`.
The fourth identity additionally requires `k < n`, so that its right-hand side is in the
intended domain of `D_(k+1)`.

Source: Steven Edwards and William Griffiths, *Delannoy Constructions*, Journal
of Integer Sequences 27 (2024), Article 24.1.8, Theorem 7
(`jis-2024-24.1.8-thm-7`). -/
public theorem genDelannoyLower_relations (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    genDelannoyLower k m n + genDelannoyLower k m (n + 1) = 2 * genDelannoyLower (k - 1) m n ∧
      genDelannoyLower k m n + genDelannoyLower k (m + 1) n =
        genDelannoyLower (k + 1) (m + 1) (n + 1) ∧
      (genDelannoyLower k m (n + 1) : ℤ) - genDelannoyLower k m n =
        2 * genDelannoyLower (k - 1) (m - 1) n ∧
      (k < n → (genDelannoyLower k (m + 1) n : ℤ) - genDelannoyLower k m n =
        genDelannoyLower (k + 1) (m + 1) n) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub1 : s + 1 - 1 = s := Nat.add_sub_cancel s 1
  have hm' : s ≤ m := by omega
  have hn' : s ≤ n := by omega
  have h1 : genDelannoyLower (s + 1) m n + genDelannoyLower (s + 1) m (n + 1) =
      2 * genDelannoyLower s m n := by
    rw [genDelannoyLower_eq_two_pow_mul_upper (s + 1) m n hm hn,
      genDelannoyLower_eq_two_pow_mul_upper (s + 1) m (n + 1) hm (by omega),
      genDelannoyLower_eq_two_pow_mul_upper s m n hm' hn',
      show n + 1 - (s + 1) = (n - (s + 1)) + 1 by omega,
      ← mul_add, genDelannoyUpper_add_succ_left (s + 1) (n - (s + 1)) (m - (s + 1)) (by omega),
      hsub1, show n - (s + 1) + 1 = n - s by omega, show m - (s + 1) + 1 = m - s by omega,
      pow_succ]
    ring
  have h2 : genDelannoyLower (s + 1) m n + genDelannoyLower (s + 1) (m + 1) n =
      genDelannoyLower (s + 2) (m + 1) (n + 1) := by
    rw [genDelannoyLower_eq_two_pow_mul_upper (s + 1) m n hm hn,
      genDelannoyLower_eq_two_pow_mul_upper (s + 1) (m + 1) n (by omega) hn,
      genDelannoyLower_eq_two_pow_mul_upper (s + 2) (m + 1) (n + 1) (by omega) (by omega),
      show m + 1 - (s + 1) = (m - (s + 1)) + 1 by omega,
      show n + 1 - (s + 2) = n - (s + 1) by omega,
      show m + 1 - (s + 2) = m - (s + 1) by omega,
      ← mul_add, genDelannoyUpper_add_succ_right (s + 1) (n - (s + 1)) (m - (s + 1)),
      pow_succ]
    ring
  have h3 : (genDelannoyLower (s + 1) m (n + 1) : ℤ) - genDelannoyLower (s + 1) m n =
      2 * genDelannoyLower s (m - 1) n := by
    rw [genDelannoyLower_eq_two_pow_mul_upper (s + 1) m (n + 1) hm (by omega),
      genDelannoyLower_eq_two_pow_mul_upper (s + 1) m n hm hn,
      genDelannoyLower_eq_two_pow_mul_upper s (m - 1) n (by omega) hn',
      show n + 1 - (s + 1) = (n - (s + 1)) + 1 by omega,
      show m - 1 - s = m - (s + 1) by omega]
    have hsub := genDelannoyUpper_succ_left_sub (s + 1) (n - (s + 1)) (m - (s + 1)) (by omega)
    rw [hsub1] at hsub
    push_cast
    rw [← mul_sub, hsub, show n - (s + 1) + 1 = n - s by omega, pow_succ]
    ring
  have h4 : s + 1 < n →
      (genDelannoyLower (s + 1) (m + 1) n : ℤ) - genDelannoyLower (s + 1) m n =
        genDelannoyLower (s + 2) (m + 1) n := by
    intro hlt
    rw [genDelannoyLower_eq_two_pow_mul_upper (s + 1) (m + 1) n (by omega) hn,
      genDelannoyLower_eq_two_pow_mul_upper (s + 1) m n hm hn,
      genDelannoyLower_eq_two_pow_mul_upper (s + 2) (m + 1) n (by omega) (by omega),
      show m + 1 - (s + 1) = (m - (s + 1)) + 1 by omega,
      show n - (s + 2) = n - (s + 1) - 1 by omega,
      show m + 1 - (s + 2) = m - (s + 1) by omega]
    have hsub := genDelannoyUpper_succ_right_sub (s + 1) (n - (s + 1)) (m - (s + 1)) (by omega)
    push_cast
    rw [← mul_sub, hsub, pow_succ]
    ring
  simpa only [hsub1] using ⟨h1, h2, h3, h4⟩

end

end DelannoyConstructions

end MetaMathlibExt

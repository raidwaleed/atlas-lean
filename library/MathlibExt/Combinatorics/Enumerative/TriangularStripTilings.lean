/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- If `Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)` for every `n ≥ 3`, then
`Q (n + 3) = Q (n + 2) + 3 * Q (n + 1) + Q n` for every `n : ℕ`. -/
private lemma Qrec_shift (Q : ℕ → ℕ)
    (hQrec : ∀ n : ℕ, 3 ≤ n →
      Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)) (n : ℕ) :
    Q (n + 3) = Q (n + 2) + 3 * Q (n + 1) + Q n := by
  simpa using hQrec (n + 3) (by omega)

/-- If `Q 0 = Q 1 = 1`, `Q 2 = 4` and `Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)` for every
`n ≥ 3`, then every value of `Q` is at least `1`. -/
private lemma Qpos (Q : ℕ → ℕ) (hQ0 : Q 0 = 1) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 4)
    (hQrec : ∀ n : ℕ, 3 ≤ n →
      Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)) : ∀ n : ℕ, 1 ≤ Q n
  | 0 => hQ0.ge
  | 1 => hQ1.ge
  | 2 => by omega
  | n + 3 => by
    have := Qpos Q hQ0 hQ1 hQ2 hQrec n
    have := Qrec_shift Q hQrec n
    omega

/-- If `Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)` for every `n ≥ 3`, then in `ℤ`,
`Q (n + 3) = Q (n + 2) + 3 * Q (n + 1) + Q n` for every `n : ℕ`. -/
private lemma Qrec_cast (Q : ℕ → ℕ)
    (hQrec : ∀ n : ℕ, 3 ≤ n →
      Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)) (n : ℕ) :
    (Q (n + 3) : ℤ) = Q (n + 2) + 3 * Q (n + 1) + Q n := by
  exact_mod_cast Qrec_shift Q hQrec n

/-- If `Q 0 = Q 1 = 1`, `Q 2 = 4` and `Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)` for every
`n ≥ 3`, then for every `k : ℕ` the consecutive values `Q (2 * k + 1)`, `Q (2 * k + 2)` and
`Q (2 * k + 3)` satisfy these three quadratic relations in `ℤ`. -/
private lemma Dall (Q : ℕ → ℕ) (hQ0 : Q 0 = 1) (hQ1 : Q 1 = 1) (hQ2 : Q 2 = 4)
    (hQrec : ∀ n : ℕ, 3 ≤ n →
      Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3)) (k : ℕ) :
    (12 * (Q (2 * k + 2) : ℤ) ^ 2 - 2 * Q (2 * k + 2) * Q (2 * k + 3) -
        2 * Q (2 * k + 3) ^ 2 + 6 * Q (2 * k + 1) * Q (2 * k + 2) +
        2 * Q (2 * k + 1) * Q (2 * k + 3) - 2 * Q (2 * k + 1) - 10 * Q (2 * k + 2) + 2 = 0) ∧
      (-4 * (Q (2 * k + 1) : ℤ) ^ 2 - 28 * Q (2 * k + 2) ^ 2 + 6 * Q (2 * k + 3) ^ 2 -
        22 * Q (2 * k + 1) * Q (2 * k + 2) - 2 * Q (2 * k + 1) * Q (2 * k + 3) +
        2 * Q (2 * k + 2) * Q (2 * k + 3) + 6 * Q (2 * k + 1) + 18 * Q (2 * k + 2) +
        4 * Q (2 * k + 3) - 2 = 0) ∧
      (-4 * (Q (2 * k + 2) : ℤ) ^ 2 - 2 * Q (2 * k + 3) ^ 2 -
        2 * Q (2 * k + 1) * Q (2 * k + 2) + 2 * Q (2 * k + 1) * Q (2 * k + 3) +
        6 * Q (2 * k + 2) * Q (2 * k + 3) + 2 * Q (2 * k + 1) + 6 * Q (2 * k + 2) -
        4 * Q (2 * k + 3) - 2 = 0) := by
  induction k with
  | zero => simp [Qrec_shift Q hQrec 0, hQ0, hQ1, hQ2]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd,
      Qrec_cast Q hQrec (2 * n + 2), Qrec_cast Q hQrec (2 * n + 1)]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination -2 * ih2 + ih3
    · linear_combination -1 * ih1 + 5 * ih2 - 5 * ih3
    · linear_combination 1 * ih1 + 2 * ih3

/--
**Quarter-period factorizations of the triangular tiling numbers.** Let
$Q \colon \mathbb{N} \to \mathbb{N}$ satisfy $Q(0) = Q(1) = 1$, $Q(2) = 4$ and
$Q(n) = Q(n-1) + 3Q(n-2) + Q(n-3)$ for every $n \ge 3$. Then for every $m \ge 1$,
$$Q(4m) = (2Q(2m-1) + 1)(2Q(2m) - 1),$$
$$Q(4m+1) = (2Q(2m) - 1)^2,$$
$$Q(4m+2) = 2(Q(2m-1) + Q(2m))(Q(2m) + Q(2m+1)),$$
$$Q(4m+3) = 2(Q(2m) + Q(2m+1))^2.$$

All values of $Q$ are at least $1$, so the subtractions above are exact. In the source, $Q(n)$ is
the number of tilings of a triangular strip.

Proves `Wanted` entry `quarter_period_factorizations`.

Source: Mark Shattuck, "Combinatorial Proofs of Some Formulas for Triangular
Tilings," Journal of Integer Sequences 17 (2014), Article 14.5.5,
Theorem (label thm2, due to Bodeen et al.), lines 103–112,
https://cs.uwaterloo.ca/journals/JIS/VOL17/Shattuck/shattuck8.tex

Source: the recurrence and initial values are equation (rec) at lines 122–125.
-/
theorem quarter_period_factorizations
    (Q : ℕ → ℕ)
    (hQ0 : Q 0 = 1)
    (hQ1 : Q 1 = 1)
    (hQ2 : Q 2 = 4)
    (hQrec : ∀ n : ℕ, 3 ≤ n →
      Q n = Q (n - 1) + 3 * Q (n - 2) + Q (n - 3))
    (m : ℕ)
    (hm : 1 ≤ m) :
    Q (4 * m) =
        (2 * Q (2 * m - 1) + 1) * (2 * Q (2 * m) - 1) ∧
      Q (4 * m + 1) = (2 * Q (2 * m) - 1) ^ 2 ∧
      Q (4 * m + 2) =
        2 * (Q (2 * m - 1) + Q (2 * m)) *
          (Q (2 * m) + Q (2 * m + 1)) ∧
      Q (4 * m + 3) =
        2 * (Q (2 * m) + Q (2 * m + 1)) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  have hpos : 1 ≤ 2 * Q (2 * k + 2) := by
    have := Qpos Q hQ0 hQ1 hQ2 hQrec (2 * k + 2)
    omega
  change Q (4 * k + 4) = (2 * Q (2 * k + 1) + 1) * (2 * Q (2 * k + 2) - 1) ∧
    Q (4 * k + 5) = (2 * Q (2 * k + 2) - 1) ^ 2 ∧
    Q (4 * k + 6) = 2 * (Q (2 * k + 1) + Q (2 * k + 2)) * (Q (2 * k + 2) + Q (2 * k + 3)) ∧
    Q (4 * k + 7) = 2 * (Q (2 * k + 2) + Q (2 * k + 3)) ^ 2
  simp only [← Nat.cast_inj (R := ℤ)]
  push_cast [Nat.cast_sub hpos]
  clear hpos
  have hr := Qrec_cast Q hQrec
  induction k with
  | zero => simp [hr, hQ0, hQ1, hQ2]
  | succ k ih =>
    obtain ⟨-, ih1, ih2, ih3⟩ := ih
    obtain ⟨D1, D2, D3⟩ := Dall Q hQ0 hQ1 hQ2 hQrec k
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]
    have g0 : (Q (4 * k + 8) : ℤ) = (2 * Q (2 * k + 3) + 1) * (2 * Q (2 * k + 4) - 1) := by
      rw [hr (4 * k + 5), ih1, ih2, ih3, hr (2 * k + 1)]
      linear_combination D1
    have g1 : (Q (4 * k + 9) : ℤ) = (2 * Q (2 * k + 4) - 1) ^ 2 := by
      rw [hr (4 * k + 6), g0, ih3, ih2, hr (2 * k + 1)]
      linear_combination D2
    have g2 : (Q (4 * k + 10) : ℤ) =
        2 * (Q (2 * k + 3) + Q (2 * k + 4)) * (Q (2 * k + 4) + Q (2 * k + 5)) := by
      rw [hr (4 * k + 7), g1, g0, ih3, hr (2 * k + 2), hr (2 * k + 1)]
      linear_combination D3
    refine ⟨g0, g1, g2, ?_⟩
    rw [hr (4 * k + 8), g2, g1, g0, hr (2 * k + 2), hr (2 * k + 1)]
    linear_combination -2 * D2 + D3


end MetaMathlibExt

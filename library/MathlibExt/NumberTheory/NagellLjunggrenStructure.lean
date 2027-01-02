/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.NagellLjunggrenSolutions
import MathlibExt.NumberTheory.NagellLjunggrenFiveCube
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveExclusion
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenExclusion
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.Multiplicity
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.NoDiagonal
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedExclusion
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallExclusion
import Mathlib.Tactic.IntervalCases

/-
The theorem `nagell_ljunggren_exponent_structure` is at the end of this file.
`FiveExclusion`, `EvenExclusion` and `SmallExclusion` finish the least-prime bound.
`Multiplicity` reduces the two counting assertions to the prime powers treated in
`RamifiedExclusion`; `NoDiagonal` handles divisibility by the exponent.

For the history of these results and the Runge argument, compare Bennett and Levin,
The Nagell–Ljunggren equation via Runge's method, arXiv:1312.4037v1, pp. 1–5 and 12–13,
including their references [2] (Bugeaud, Hanrot and Mignotte) and [7] (Bugeaud and
Mihăilescu). The even case uses Cassels' divisibility for consecutive powers.
The formalization makes no claim of independence or priority.
-/

namespace MetaMathlibExt
open NagellLjunggrenStructure.Internal

private def Fresh (x y n q : ℕ) : Prop :=
  (x, y, n, q) ≠ (3, 11, 5, 2) ∧ (x, y, n, q) ≠ (7, 20, 4, 2) ∧
    (x, y, n, q) ≠ (18, 7, 3, 3)

private theorem exponent_one {y m : ℕ} (hy : 2 ≤ y)
    (h : y ^ m = 11 ∨ y ^ m = 20 ∨ y ^ m = 7) : m = 1 := by
  by_contra hne
  have hm : 2 ≤ m := by
    by_cases h0 : m = 0
    · simp [h0] at h
    omega
  have h20 : y ^ m ≤ 20 := by omega
  have hb : y ≤ 4 := by
    by_contra! h5
    have hsq := Nat.pow_le_pow_left (show 5 ≤ y from h5) 2
    have hs := Nat.pow_le_pow_right (show 0 < y by omega) hm
    omega
  have h4 : m ≤ 4 := by
    by_contra! h5
    have hsq := Nat.pow_le_pow_left hy 5
    have hs := Nat.pow_le_pow_right (show 0 < y by omega) (show 5 ≤ m from h5)
    omega
  interval_cases y <;> interval_cases m <;> norm_num at h

private theorem reduce_prime {x y n q l : ℕ} (hy : 2 ≤ y) (hq : 2 ≤ q)
    (h : (x ^ n - 1) / (x - 1) = y ^ q) (hnew : Fresh x y n q) (hd : l ∣ q) :
    ∃ w : ℕ, 2 ≤ w ∧ (x ^ n - 1) / (x - 1) = w ^ l ∧ Fresh x w n l := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq)
  refine ⟨y ^ m, hy.trans (Nat.le_pow hm), ?_, ?_⟩
  · rwa [← pow_mul, mul_comm m l]
  by_cases he : m = 1
  · simpa [he] using hnew
  unfold Fresh
  simp only [ne_eq, Prod.mk.injEq]
  exact ⟨fun h1 => he (exponent_one hy (.inl h1.2.1)),
    fun h2 => he (exponent_one hy (.inr (.inl h2.2.1))),
    fun h3 => he (exponent_one hy (.inr (.inr h3.2.1)))⟩

private theorem multiplicity_bound {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (hm : 29 ≤ n.minFac) : ArithmeticFunction.cardFactors n ≤ 4 := by
  rcases multiplicity_alternatives hx hy hn hl hl3 h hm with hΩ | ⟨rfl, p, hp, h29, hd, rfl⟩
  · exact hΩ
  · exact (no_fifth_ramified hx hp h29 hd h).elim

private theorem cube_prime {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 29 ≤ n.minFac) : n.Prime := by
  rcases cube_alternatives hx hy hn h hm with hp | ⟨p, hp, h29, hd, rfl⟩
  · exact hp
  · exact (no_cube_ramified hx hp h29 hd h).elim

private theorem prime_case {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (h : (x ^ n - 1) / (x - 1) = y ^ l) (hnew : Fresh x y n l) :
    29 ≤ n.minFac ∧ ArithmeticFunction.cardFactors n ≤ 4 ∧ (l ∣ n → n = l) := by
  have hcond : ¬(l = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (l = 3 ∧ n % 6 ≠ 5)) := by
    intro hd
    exact (nagell_ljunggren_solutions x y n l hx hy hn hl.two_le h hd).elim hnew.1
      (fun ho => ho.elim hnew.2.1 hnew.2.2)
  have h3 : ¬3 ∣ n := fun h3 => hcond (.inr (.inl h3))
  have h4 : ¬4 ∣ n := fun h4 => hcond (.inr (.inr (.inl h4)))
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have h5 : ¬5 ∣ n := by
    intro hd
    by_cases e : l = 3
    · subst l
      exact nagell_ljunggren_cube_of_five_dvd x y n hx hy hn hd h
    have hne : l ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hl)
    have hl5 : 5 ≤ l := by omega
    exact five_exclusion hx hn hl hl5 h hd
  have h2 := even_exclusion hx hy hn hl hl3 h h3 h4 h5
  have hm := remaining_small hx hy hn hl hl3 h h2 h3 h5
  have hΩ := multiplicity_bound hx hy hn hl hl3 h hm
  exact ⟨hm, hΩ, no_diagonal hx hy hn hl h hm hΩ⟩

/-- **Structure of a further solution of the Nagell–Ljunggren equation.** Let $x, y, n, q$ be
natural numbers with $x \ge 2$, $y \ge 2$, $n \ge 3$ and $q \ge 2$ such that
$(x^n - 1)/(x - 1) = y^q$, and suppose that $(x, y, n, q)$ is none of the known solutions
$(3, 11, 5, 2)$, $(7, 20, 4, 2)$ and $(18, 7, 3, 3)$. Then the least prime divisor of $n$ is at
least $29$, $n$ has at most four prime factors counted with multiplicity, $n$ is prime if
$q = 3$, and $n = q$ if $q \mid n$.

The source attributes the result to Bugeaud and Mihăilescu and to its references [2], [4].

Source: Tran Duc Son, *On the Nagell--Ljunggren Equation \frac{x^{5}-1}{x-1}=y^{3}*,
INTEGERS 26 (2026), Article A44, Theorem 2 (`integers-2026-A44-thm-2`). -/
public theorem nagell_ljunggren_exponent_structure (x y n q : ℕ) (hx : 2 ≤ x)
    (hy : 2 ≤ y) (hn : 3 ≤ n) (hq : 2 ≤ q) (h : (x ^ n - 1) / (x - 1) = y ^ q)
    (hnew : (x, y, n, q) ≠ (3, 11, 5, 2) ∧ (x, y, n, q) ≠ (7, 20, 4, 2) ∧
      (x, y, n, q) ≠ (18, 7, 3, 3)) :
    29 ≤ n.minFac ∧ ArithmeticFunction.cardFactors n ≤ 4 ∧ (q = 3 → n.Prime) ∧
      (q ∣ n → n = q) := by
  have hl := Nat.minFac_prime (n := q) (by omega)
  obtain ⟨w, hw, he, hf⟩ := reduce_prime hy hq h hnew (Nat.minFac_dvd q)
  obtain ⟨hm, hΩ, hd⟩ := prime_case hx hw hn hl he hf
  refine ⟨hm, hΩ, ?_, ?_⟩
  · rintro rfl
    exact cube_prime hx hy hn h hm
  · intro hq'
    have heq := hd ((Nat.minFac_dvd q).trans hq')
    exact Nat.dvd_antisymm (heq ▸ Nat.minFac_dvd q) hq'

end MetaMathlibExt

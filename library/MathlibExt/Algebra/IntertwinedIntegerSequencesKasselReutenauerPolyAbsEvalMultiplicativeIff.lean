/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination


/-!
# Absolute multiplicativity of Kassel–Reutenauer evaluations

The coprime pairs `(2, 3)` and `(2, 5)` restrict the possible evaluation integers.
For the reverse implication, the odd-divisor formula identifies evaluation at `2` with the sum
of divisors and the other three evaluations, up to sign and a factor at `3`, with sums of
quadratic characters. These divisor sums are multiplicative on coprime positive indices.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.5
(arXiv:2507.15780).
-/

open Polynomial

namespace MetaMathlibExt

private theorem partial_eval_recurrence (N : ℤ) (k : ℕ) :
    (chebyshevCPartialSum (k + 2)).eval N =
      N * (chebyshevCPartialSum (k + 1)).eval N - (chebyshevCPartialSum k).eval N := by
  rw [chebyshevCPartialSum_recurrence (k + 1) (by omega)]
  simp

private theorem small_evaluations (N : ℤ) :
    (kasselReutenauerPoly 2).eval N = N + 1 ∧
    (kasselReutenauerPoly 3).eval N = N ^ 2 + N - 2 ∧
    (kasselReutenauerPoly 6).eval N = N ^ 5 + N ^ 4 - 4 * N ^ 3 - 3 * N ^ 2 + 3 * N + 2 := by
  have h2p : (Nat.divisors 2).filter (fun d => Odd d ∧
      0 ≤ ((2 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h2n : (Nat.divisors 2).filter (fun d => Odd d ∧
      ((2 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = ∅ := by decide
  have h3p : (Nat.divisors 3).filter (fun d => Odd d ∧
      0 ≤ ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h3n : (Nat.divisors 3).filter (fun d => Odd d ∧
      ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {3} := by decide
  have h6p : (Nat.divisors 6).filter (fun d => Odd d ∧
      0 ≤ ((6 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1, 3} := by decide
  have h6n : (Nat.divisors 6).filter (fun d => Odd d ∧
      ((6 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = ∅ := by decide
  constructor
  · rw [kasselReutenauerPoly_eq_oddDivisor_sum 2 (by decide), h2p, h2n]
    norm_num [chebyshevCPartialSum_one_two.1]
  constructor
  · rw [kasselReutenauerPoly_eq_oddDivisor_sum 3 (by decide), h3p, h3n]
    norm_num [chebyshevCPartialSum_one_two.2, chebyshevCPartialSum_zero]
    ring
  · rw [kasselReutenauerPoly_eq_oddDivisor_sum 6 (by decide), h6p, h6n]
    norm_num [partial_eval_recurrence, chebyshevCPartialSum_one_two.1, chebyshevCPartialSum_zero]
    ring

private theorem obstruction_at_one :
    |(kasselReutenauerPoly 10).eval (1 : ℤ)| ≠
      |(kasselReutenauerPoly 2).eval (1 : ℤ)| * |(kasselReutenauerPoly 5).eval (1 : ℤ)| := by
  have h5p : (Nat.divisors 5).filter (fun d => Odd d ∧
      0 ≤ ((5 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h5n : (Nat.divisors 5).filter (fun d => Odd d ∧
      ((5 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {5} := by decide
  have h10p : (Nat.divisors 10).filter (fun d => Odd d ∧
      0 ≤ ((10 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h10n : (Nat.divisors 10).filter (fun d => Odd d ∧
      ((10 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {5} := by decide
  rw [kasselReutenauerPoly_eq_oddDivisor_sum 5 (by decide), h5p, h5n,
    kasselReutenauerPoly_eq_oddDivisor_sum 10 (by decide), h10p, h10n,
    (small_evaluations 1).1]
  norm_num [partial_eval_recurrence, chebyshevCPartialSum_one_two.1, chebyshevCPartialSum_zero]

private theorem necessary_values (N : ℤ)
    (h : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n →
      |(kasselReutenauerPoly (m * n)).eval N| =
        |(kasselReutenauerPoly m).eval N| * |(kasselReutenauerPoly n).eval N|) :
    N = -2 ∨ N = -1 ∨ N = 0 ∨ N = 2 := by
  have h23 := h 2 3 (by decide) (by decide) (by decide)
  norm_num only at h23
  rw [(small_evaluations N).1, (small_evaluations N).2.1,
    (small_evaluations N).2.2, ← abs_mul] at h23
  have hc : N = -2 ∨ N = -1 ∨ N = 0 ∨ N = 1 ∨ N = 2 := by
    rcases abs_eq_abs.mp h23 with he | he
    · have hf : (N + 1) ^ 2 * (N - 1) * (N - 2) * (N + 2) = 0 := by
        linear_combination he
      simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hf
      omega
    · have hf : N * (N - 1) ^ 2 * (N + 1) * (N + 2) = 0 := by
        linear_combination he
      simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hf
      omega
  have hne : N ≠ 1 := by
    intro he
    subst N
    exact obstruction_at_one (h 2 5 (by decide) (by decide) (by decide))
  omega

private noncomputable def signedPartialEval (N r : ℤ) : ℤ :=
  if 0 ≤ r then (chebyshevCPartialSum r.toNat).eval N
    else -(chebyshevCPartialSum (-r - 1).toNat).eval N

private theorem eval_odd_sum (N : ℤ) (n : ℕ) :
    (kasselReutenauerPoly n).eval N = ∑ d ∈ n.divisors.filter Odd,
      signedPartialEval N ((n / d : ℕ) - ((d + 1) / 2 : ℕ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [kasselReutenauerPoly, kasselReutenauerCoeff]
  rw [kasselReutenauerPoly_eq_oddDivisor_sum n hn]
  simp only [eval_sub, eval_finsetSum, Finset.sum_filter, ← Finset.sum_sub_distrib,
    signedPartialEval]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases ho : Odd d <;> simp only [ho, true_and, false_and, ite_true, ite_false, sub_self]
  split_ifs <;> first | omega | simp

private def periodicEval (N r : ℤ) : ℤ :=
  if N = -2 then if r % 2 = 0 then 1 else -1
  else if N = -1 then if r % 3 = 0 then 1 else if r % 3 = 1 then 0 else -1
  else if r % 4 ≤ 1 then 1 else -1

private theorem partial_eval_periodic (N : ℤ) (hN : N = -2 ∨ N = -1 ∨ N = 0) (n : ℕ) :
    (chebyshevCPartialSum n).eval N = periodicEval N n := by
  rcases hN with rfl | rfl | rfl <;>
    induction n using Nat.twoStepInduction with
    | zero => norm_num [chebyshevCPartialSum_zero, periodicEval]
    | one => norm_num [chebyshevCPartialSum_one_two.1, periodicEval]
    | more n ih0 ih1 =>
      rw [partial_eval_recurrence, ih0, ih1]
      norm_num [periodicEval]
      split_ifs <;> omega

private theorem signed_eval_periodic (N : ℤ) (hN : N = -2 ∨ N = -1 ∨ N = 0) (r : ℤ) :
    signedPartialEval N r = periodicEval N r := by
  unfold signedPartialEval
  split_ifs with hr
  · rw [partial_eval_periodic N hN, Int.toNat_of_nonneg hr]
  · have hs : 0 ≤ -r - 1 := by omega
    rw [partial_eval_periodic N hN, Int.toNat_of_nonneg hs]
    rcases hN with rfl | rfl | rfl <;>
      norm_num [periodicEval] <;> split_ifs <;> omega

private theorem partial_eval_two (n : ℕ) :
    (chebyshevCPartialSum n).eval (2 : ℤ) = 2 * n + 1 := by
  induction n with
  | zero => simp [chebyshevCPartialSum_zero]
  | succ n ih =>
    rw [chebyshevCPartialSum_succ, eval_add, ih, Chebyshev.C_eval_two]
    push_cast
    ring

private theorem signed_eval_two (r : ℤ) : signedPartialEval 2 r = 2 * r + 1 := by
  unfold signedPartialEval
  split_ifs with hr
  · rw [partial_eval_two, Int.toNat_of_nonneg hr]
  · have hs : 0 ≤ -r - 1 := by omega
    rw [partial_eval_two, Int.toNat_of_nonneg hs]
    ring

private theorem odd_divisor_balance (f : ℕ → ℤ) (c : ℤ)
    (hc : ∀ d : ℕ, f (2 * d) = c * f d) (n : ℕ) :
    (∑ d ∈ n.divisors.filter Odd, (f d - c * f (n / d))) =
      (1 - c) * ∑ d ∈ n.divisors, f d := by
  have heven : ∑ p ∈ n.divisorsAntidiagonal with ¬ Odd p.1, f p.1 =
      ∑ p ∈ n.divisorsAntidiagonal with ¬ Odd p.2, c * f p.1 := by
    symm
    refine Finset.sum_nbij' (fun p => (2 * p.1, p.2 / 2)) (fun p => (p.1 / 2, 2 * p.2))
      ?_ ?_ ?_ ?_ fun p _ => (hc p.1).symm <;>
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Nat.not_odd_iff_even,
        even_iff_two_dvd, Prod.forall, Prod.mk.injEq] <;>
      rintro a b ⟨⟨rfl, h⟩, k, rfl⟩ <;> simp_all [mul_assoc, mul_left_comm]
  have hswap := Finset.sum_equiv (s := n.divisorsAntidiagonal.filter fun p => Odd p.1)
    (t := n.divisorsAntidiagonal.filter fun p => Odd p.2) (f := fun p => f p.2)
    (g := fun p => f p.1) (Equiv.prodComm ℕ ℕ) (by simp) (by simp)
  have hfirst := Finset.sum_filter_add_sum_filter_not n.divisorsAntidiagonal
    (fun p => Odd p.1) (fun p => f p.1)
  have hsecond := Finset.sum_filter_add_sum_filter_not n.divisorsAntidiagonal
    (fun p => Odd p.2) (fun p => f p.1)
  rw [Finset.sum_filter, ← Nat.sum_divisorsAntidiagonal
    (fun d b => if Odd d then f d - c * f b else 0), ← Finset.sum_filter,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hswap,
    ← Nat.sum_divisorsAntidiagonal (fun d _ => f d)]
  rw [← Finset.mul_sum] at heven
  linear_combination hfirst - c * hsecond - heven

/-- Let $N$ be an integer and let $f,s:\mathbb N\to\mathbb Z$ satisfy $f(ab)=f(a)f(b)$ for all
$a,b$, $f(2)\ne1$, and $|s(mn)|=|s(m)|\,|s(n)|$ for all coprime $m,n$. For an integer $r$, let
$e_N(r)$ be the value at $N$ of the Chebyshev partial sum of index $r$ if $r\ge0$, and minus the
value at $N$ of the one of index $-r-1$ if $r<0$. Suppose that
$(1-f(2))\,e_N(b-\lfloor(d+1)/2\rfloor)=s(db)\,(f(d)-f(2)f(b))$ for all odd natural numbers $d$ and
all natural numbers $b$. Then the absolute values at $N$ of the Kassel–Reutenauer polynomials
satisfy $|\bar P_{mn}(N)|=|\bar P_m(N)|\,|\bar P_n(N)|$ for all coprime natural numbers $m,n$. -/
private theorem abs_eval_mul_of_term (N : ℤ) (f s : ℕ → ℤ) (hf : ∀ a b, f (a * b) = f a * f b)
    (hf2 : f 2 ≠ 1) (hs : ∀ m n : ℕ, m.Coprime n → |s (m * n)| = |s m| * |s n|)
    (hterm : ∀ d b : ℕ, Odd d → (1 - f 2) * signedPartialEval N ((b : ℤ) - ((d + 1) / 2 : ℕ)) =
      s (d * b) * (f d - f 2 * f b)) (m n : ℕ) (hmn : m.Coprime n) :
    |(kasselReutenauerPoly (m * n)).eval N| =
      |(kasselReutenauerPoly m).eval N| * |(kasselReutenauerPoly n).eval N| := by
  have heval (k : ℕ) : (kasselReutenauerPoly k).eval N = s k * ∑ d ∈ k.divisors, f d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hf2.symm)
    rw [mul_left_comm, ← odd_divisor_balance f (f 2) (hf 2), eval_odd_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hd
    rw [hterm d _ ho, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hsum : ∑ d ∈ (m * n).divisors, f d = (∑ d ∈ m.divisors, f d) * ∑ d ∈ n.divisors, f d := by
    rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hmn.mul_injOn_divisors,
      Finset.sum_product, Finset.sum_mul_sum]
    simp only [hf]
  rw [heval, heval, heval, hsum, abs_mul, abs_mul, abs_mul, abs_mul, hs m n hmn]
  ring

private def zeroSign (n : ℕ) : ℤ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else -1

private theorem neg_two_term (d b : ℕ) (hd : Odd d) :
    periodicEval (-2) ((b : ℤ) - ((d + 1) / 2 : ℕ)) =
      (if (d * b) % 2 = 1 then 1 else -1) * ZMod.χ₄ d := by
  have ho := Nat.odd_iff.mp hd
  rw [Nat.mul_mod, ho]
  simp only [periodicEval, ZMod.χ₄_nat_eq_if_mod_four]
  norm_num
  split_ifs <;> omega

private theorem zero_term (d b : ℕ) (hd : Odd d) :
    periodicEval 0 ((b : ℤ) - ((d + 1) / 2 : ℕ)) = zeroSign (d * b) * ZMod.χ₈' d := by
  have ho := Nat.odd_iff.mp hd
  have hhalf : 2 * ((d + 1) / 2) = d + 1 := by omega
  have hd8 : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb4 : b % 4 < 4 := Nat.mod_lt _ (by decide)
  have hd4 : d % 4 = d % 8 % 4 := by omega
  rw [zeroSign, Nat.mul_mod, hd4]
  simp only [periodicEval, ZMod.χ₈'_nat_eq_if_mod_eight]
  norm_num only
  interval_cases hd' : d % 8 <;> interval_cases hb' : b % 4 <;>
    norm_num only [hd', hb', ho] <;> split_ifs <;> simp_all <;> omega

private theorem char_three_residue (a : ℕ) :
    quadraticChar (ZMod 3) a = if a % 3 = 0 then 0 else if a % 3 = 1 then 1 else -1 := by
  have hm : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by simp
  rw [hm]
  have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 3 <;> norm_num; decide

private def threeFactor (n : ℕ) : ℤ := if n % 3 = 0 then -2 else 1

private theorem neg_one_term (d b : ℕ) (hd : Odd d) :
    2 * periodicEval (-1) ((b : ℤ) - ((d + 1) / 2 : ℕ)) =
      threeFactor (d * b) * (quadraticChar (ZMod 3) d + quadraticChar (ZMod 3) b) := by
  have ho := Nat.odd_iff.mp hd
  have hhalf : 2 * ((d + 1) / 2) = d + 1 := by omega
  have hd6 : d % 6 < 6 := Nat.mod_lt _ (by decide)
  have hb3 : b % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd3 : d % 3 = d % 6 % 3 := by omega
  rw [threeFactor, Nat.mul_mod, hd3]
  simp only [periodicEval, char_three_residue, hd3]
  norm_num only
  interval_cases hd' : d % 6 <;> interval_cases hb' : b % 3 <;>
    norm_num only [hd', hb', ho] <;> split_ifs <;> simp_all <;> omega

private theorem threeFactor_mul (m n : ℕ) (hmn : m.Coprime n) :
    threeFactor (m * n) = threeFactor m * threeFactor n := by
  have hnot (hm : 3 ∣ m) (hn : 3 ∣ n) := Nat.not_coprime_of_dvd_of_dvd (by decide) hm hn hmn
  simp only [threeFactor, ← Nat.dvd_iff_mod_eq_zero, Nat.prime_three.dvd_mul]
  split_ifs <;> simp_all

/-- **Integers at which $|\bar P_n|$ is multiplicative.** Let $\bar P_n$ be the
Kassel–Reutenauer polynomial and let $N$ be an integer. Then
$|\bar P_{mn}(N)| = |\bar P_m(N)|\,|\bar P_n(N)|$ for all coprime positive integers $m$ and $n$
if and only if $N \in \{-2, -1, 0, 2\}$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.5
(`jis-2026-26.4.4-prop-5`). -/
public theorem kasselReutenauerPoly_abs_eval_multiplicative_iff (N : ℤ) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n →
        |(kasselReutenauerPoly (m * n)).eval N| =
          |(kasselReutenauerPoly m).eval N| * |(kasselReutenauerPoly n).eval N|) ↔
      N = -2 ∨ N = -1 ∨ N = 0 ∨ N = 2
    := by
  constructor
  · exact necessary_values N
  · rintro (rfl | rfl | rfl | rfl) m n _hm _hn hmn
    · refine abs_eval_mul_of_term (-2) (fun d => ZMod.χ₄ d) (fun n => if n % 2 = 1 then 1 else -1)
        (fun _ _ => by simp only [Nat.cast_mul, map_mul]) (by decide)
        (fun _ _ _ => by split_ifs <;> simp) (fun d b hd => ?_) m n hmn
      rw [signed_eval_periodic (-2) (by simp), neg_two_term d b hd]
      simp [show ZMod.χ₄ 2 = 0 by decide]
    · have htwo : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := by decide
      refine abs_eval_mul_of_term (-1) (fun d => quadraticChar (ZMod 3) d) threeFactor
        (fun _ _ => by simp only [Nat.cast_mul, map_mul]) (by decide)
        (fun m n h => by rw [threeFactor_mul m n h, abs_mul])
        (fun d b hd => ?_) m n hmn
      rw [signed_eval_periodic (-1) (by simp), Nat.cast_ofNat, htwo]
      linear_combination neg_one_term d b hd
    · refine abs_eval_mul_of_term 0 (fun d => ZMod.χ₈' d) zeroSign
        (fun _ _ => by simp only [Nat.cast_mul, map_mul]) (by decide)
        (fun _ _ _ => by unfold zeroSign; split_ifs <;> simp) (fun d b hd => ?_) m n hmn
      rw [signed_eval_periodic 0 (by simp), zero_term d b hd]
      simp [show ZMod.χ₈' 2 = 0 by decide]
    · refine abs_eval_mul_of_term 2 (fun d => d) (fun _ => 1) (by simp) (by decide) (by simp)
        (fun d b hd => ?_) m n hmn
      rw [signed_eval_two]
      have ho := Nat.odd_iff.mp hd
      push_cast
      omega

end MetaMathlibExt

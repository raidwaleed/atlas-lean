/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry1Euleriangf

@[expose] public section

/-!
# Ramanujan's Notebooks, Part I, Chapter 5, Entry 1

For a real sequence $a$, a real step $h$ and a real polynomial $p$ of degree $d$ (take $d = 0$
for the zero polynomial), put $S_a(h,p) = \sum_{n=0}^d a_n h^n p^{(n)}$. The unique sequence
satisfying $S_a(h,p)(x+h) - S_a(h,p)(x) = h p'(x)$ as a polynomial identity for every $p$ and
$h$ is $a_n = B_n/n!$, where $B_n$ are the Bernoulli numbers with $B_1 = -1/2$.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch5

namespace Entry1

open scoped Nat Real BigOperators Interval Polynomial
open Filter Finset Complex Topology
open Entry1Euleriangf (chapter5DerivativeExpansion)

noncomputable section

/-- The coefficient `bernoulli n / n!`, with Mathlib's `bernoulli` (the convention
with `bernoulli 1 = -1 / 2`). -/
def chapter5Entry1MinusCoeff (n : ℕ) : ℝ :=
  (bernoulli n : ℝ) / (n.factorial : ℝ)

open Polynomial

-- At zero the last term cancels, and every earlier term has a common factor h^m.
private lemma shift_X_pow_at_zero (a : ℕ → ℝ) (h : ℝ) (m : ℕ) :
    (chapter5DerivativeExpansion a h (X ^ m)).eval h -
      (chapter5DerivativeExpansion a h (X ^ m)).eval 0 =
        h ^ m * ∑ n ∈ range m, a n * m.descFactorial n := by
  have eval_pow (x : ℝ) : (chapter5DerivativeExpansion a h (X ^ m)).eval x =
      ∑ n ∈ range (m + 1), a n * h ^ n * m.descFactorial n * x ^ (m - n) := by
    unfold chapter5DerivativeExpansion
    simp [eval_finsetSum, iterate_derivative_X_pow_eq_C_mul, mul_assoc]
  rw [eval_pow, eval_pow, sum_range_succ, sum_range_succ, Nat.sub_self, pow_zero, pow_zero,
    add_sub_add_right_eq_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hnm := mem_range.mp hn
  rw [zero_pow (Nat.sub_ne_zero_of_lt hnm), ← pow_mul_pow_sub h hnm.le]
  ring

private lemma bernoulli_recurrence (m : ℕ) :
    ∑ n ∈ range m, chapter5Entry1MinusCoeff n * m.descFactorial n =
      if m = 1 then 1 else 0 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (_root_.sum_bernoulli m)
  push_cast at h
  rw [apply_ite ((↑) : ℚ → ℝ), Rat.cast_one, Rat.cast_zero] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro n _
  unfold chapter5Entry1MinusCoeff
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [n.factorial_ne_zero]

private lemma identity_at_zero (phi : ℝ[X]) (h : ℝ) :
    (chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi).eval h -
      (chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi).eval 0 =
        h * phi.derivative.eval 0 := by
  -- A common truncation bound makes the expansion a linear map throughout the induction.
  let S : Module.End ℝ ℝ[X] := ∑ n ∈ range (phi.natDegree + 1),
    (chapter5Entry1MinusCoeff n * h ^ n) • (derivative ^ n)
  have hS (p : ℝ[X]) (hp : p.natDegree ≤ phi.natDegree) :
      S p = chapter5DerivativeExpansion chapter5Entry1MinusCoeff h p := by
    unfold chapter5DerivativeExpansion
    simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, pow_apply_eq_iterate, smul_eq_C_mul]
    refine (sum_subset (range_mono (Nat.succ_le_succ hp)) ?_).symm
    intro n _ hn
    rw [iterate_derivative_eq_zero (by simpa [Nat.lt_succ_iff] using hn), mul_zero]
  rw [← hS phi le_rfl]
  refine induction_with_natDegree_le (fun p => (S p).eval h - (S p).eval 0 =
    h * p.derivative.eval 0) phi.natDegree ?_ (fun m r _ hm => ?_)
      (fun p q _ _ hp hq => ?_) phi le_rfl
  · simp only [LinearMap.map_zero, eval_zero, sub_zero, mul_zero]
  · simp only [← smul_eq_C_mul, map_smul, eval_smul, ← smul_sub]
    rw [hS _ ((natDegree_X_pow_le m).trans hm), shift_X_pow_at_zero, bernoulli_recurrence,
      derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    match m with
    | 0 => simp
    | 1 => simp [mul_comm]
    | m + 2 => simp
  · simp only [map_add, eval_add]
    rw [add_sub_add_comm, hp, hq, mul_add]

private lemma general_identity (phi : ℝ[X]) (h : ℝ) :
    taylor h (chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi) -
      chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi = C h * phi.derivative := by
  refine Polynomial.funext fun x => ?_
  -- Translating the input by x carries the identity at zero to the identity at x.
  have hd : Function.Commute (taylor x) derivative := taylor_derivative x
  have hs (y : ℝ) : (chapter5DerivativeExpansion chapter5Entry1MinusCoeff h (taylor x phi)).eval y =
      (chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi).eval (y + x) := by
    unfold chapter5DerivativeExpansion
    simp only [natDegree_taylor, eval_finsetSum, eval_mul, eval_C,
      fun n => (hd.iterate_right n phi).symm, taylor_eval]
  rw [eval_sub, taylor_eval, eval_mul, eval_C]
  simpa only [hs, ← taylor_derivative, taylor_eval, zero_add, add_comm h x] using
    identity_at_zero (taylor x phi) h

/-- **Ramanujan's operator identity for the Bernoulli numbers.** For a sequence
$a = (a_n)_{n \ge 0}$ of real numbers, a real number $h$ and a real polynomial $\varphi$ of
degree $d$ (with $d = 0$ for $\varphi = 0$), let
$S_a(h, \varphi) = \sum_{n=0}^{d} a_n h^n \varphi^{(n)}$. Let $b_n = B_n / n!$, where $B_n$ are
the Bernoulli numbers with $B_1 = -\tfrac12$. Then for every real polynomial $\varphi$ and every
real $h$, $S_b(h, \varphi)(x + h) - S_b(h, \varphi)(x) = h \varphi'(x)$ as polynomials in $x$.
Moreover $b$ is the only such sequence: if a real sequence $a$ satisfies
$S_a(h, \varphi)(x + h) - S_a(h, \varphi)(x) = h \varphi'(x)$ for every real polynomial $\varphi$
and every real $h$, then $a_n = b_n$ for every $n$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 5.
Proves `Wanted` entry `ramanujan_part1_ch5_entry1`. The source's shift `p(x) ↦ p(x + h)` is
`Polynomial.taylor h`, and the operator `∑ aₙ hⁿ Dⁿ` is
`Entry1Euleriangf.chapter5DerivativeExpansion`.
-/
theorem ramanujan_part1_ch5_entry1 :
    (∀ (phi : ℝ[X]) (h : ℝ),
      Polynomial.taylor h
          (chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi) -
        chapter5DerivativeExpansion chapter5Entry1MinusCoeff h phi =
      Polynomial.C h * phi.derivative) ∧
    ∀ a : ℕ → ℝ,
      (∀ (phi : ℝ[X]) (h : ℝ),
        Polynomial.taylor h (chapter5DerivativeExpansion a h phi) -
            chapter5DerivativeExpansion a h phi =
          Polynomial.C h * phi.derivative) →
      a = chapter5Entry1MinusCoeff := by
  refine ⟨general_identity, fun a H => funext fun n => ?_⟩
  -- For X^(n+1) and h = 1 the difference at zero determines a n from earlier coefficients.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have heq := congrArg (Polynomial.eval 0)
      ((H (X ^ (n + 1)) 1).trans (general_identity _ _).symm)
    simp only [eval_sub, taylor_eval, zero_add, shift_X_pow_at_zero, one_pow, one_mul] at heq
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)] ] at heq
    refine mul_right_cancel₀ ?_ (add_left_cancel heq)
    exact_mod_cast (Nat.descFactorial_pos.mpr n.le_succ).ne'

end

end Entry1

end MathlibExt.Analysis.Ramanujan.Part1Ch5

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry8Arcsin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.TanBounds

@[expose] public section

section

/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.

This file proves Entry 23: for real `x` with `|x| ≤ π / 4`, a series in powers of `tan x` and two
series in powers of `sin x` and of `sin (2 * x)` converge absolutely and satisfy a linear identity.

The three series are `F (tan x)`, `G (sin x)` and `G (sin (2 * x))`, where `F z` and `G z` have the
form `∑ a k / (2 * k + 2) ^ 2 * z ^ (2 * k + 2)` with `a k ^ 2 ≤ k + 1` for all `k`. By this bound
they converge absolutely and are continuous for `|z| ≤ 1`.

With `f = tan` on `(-π / 4, π / 4)` for `F`, and `f = sin` on `(-π / 2, π / 2)` for `G`, we have
`(∑ a k * f u ^ (2 * k + 1)) * f' u = u`. For `tan` this is a Cauchy product, and for `sin` it
follows from a recurrence for the coefficients. Two termwise integrations then show that
`F (tan u)` and `G (sin u)` have derivative `u ^ 2 / 2 / f u * f' u` (`0` at `u = 0`). So both sides
of the identity have the same derivative on `(-π / 4, π / 4)` and the same value at `0`, and by
continuity they agree on `[-π / 4, π / 4]`.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry23Ramanujanpi2

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Filter Finset Topology MeasureTheory
open Entry8Arcsin (chapter9OddHarmonic)

noncomputable section

def chapter9Entry23LeftTerm (x : ℝ) (j : ℕ) : ℝ :=
  let k := j + 1
  (-1 : ℝ) ^ j * chapter9OddHarmonic k * Real.tan x ^ (2 * k) /
    (((2 * k : ℕ) : ℝ) ^ 2)

def chapter9Entry23FactorialTerm (u : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2) *
      Real.sin u ^ (2 * k + 2) /
    (((2 * k + 1).factorial : ℝ) * (((2 * k + 2 : ℕ) : ℝ) ^ 2))

/-- If `|b k| ≤ 2 * k + 1` for all `k`, then `∑ b k * z ^ (2 * k + i)` converges for every real `z`
with `|z| < 1`. -/
private lemma summable_series {b : ℕ → ℝ} (i : ℕ) (hb : ∀ k, |b k| ≤ 2 * k + 1) {z : ℝ}
    (hz : |z| < 1) : Summable fun k => b k * z ^ (2 * k + i) := by
  have hz' : ‖|z|‖ < 1 := by simpa using hz
  refine .of_norm_bounded (((summable_pow_mul_geometric_of_norm_lt_one 1 hz').mul_left 2).add
    (summable_geometric_of_norm_lt_one hz')) fun k => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ (2 * k + 1) * |z| ^ k := by
        gcongr ?_ * ?_
        exacts [hb k, pow_le_pow_of_le_one (abs_nonneg z) hz.le (by omega)]
    _ = _ := by ring

/-- Termwise differentiation of a real power series composed with a real function `f`. Let
`b k * (2 * k + i + 1) = b' k` and `|b' k| ≤ 2 * k + 1` for all `k`, and let `f` have derivative
`f'` at `u`, where `|f u| < 1`. Then `∑ b k * f y ^ (2 * k + i + 1)`, as a function of `y`, has
derivative `(∑ b' k * f u ^ (2 * k + i)) * f'` at `u`. -/
private lemma hasDerivAt_series {b b' : ℕ → ℝ} (i : ℕ) (hb : ∀ k, b k * (2 * k + i + 1) = b' k)
    (hb' : ∀ k, |b' k| ≤ 2 * k + 1) {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u)
    (hu : |f u| < 1) :
    HasDerivAt (fun y => ∑' k, b k * f y ^ (2 * k + i + 1))
      ((∑' k, b' k * f u ^ (2 * k + i)) * f') u := by
  obtain ⟨r, hur, hr1⟩ := exists_between hu
  have hr0 : 0 < r := (abs_nonneg _).trans_lt hur
  have hd (k : ℕ) (y : ℝ) :
      HasDerivAt (fun y => b k * y ^ (2 * k + i + 1)) (b' k * y ^ (2 * k + i)) y := by
    simpa [← hb, mul_assoc] using (hasDerivAt_pow (2 * k + i + 1) y).const_mul (b k)
  refine (hasDerivAt_tsum_of_isPreconnected (summable_series i hb' (by rwa [abs_of_pos hr0])).norm
    isOpen_Ioo isPreconnected_Ioo (fun k y _ => hd k y) (fun k y hy => ?_) (y₀ := 0)
    (by simpa using hr0) (by simp) (abs_lt.1 hur)).comp u hf
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hr0.le]
  gcongr
  exact (abs_lt.2 hy).le

/-- Two real functions with the same derivative at every point of `(-r, r)` and the same value at
`0` agree on `(-r, r)`. -/
private lemma eqOn_of_hasDerivAt {r : ℝ} {f g f' : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt f (f' y) y)
    (hg : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt g (f' y) y) (h0 : f 0 = g 0) :
    Set.EqOn f g (Set.Ioo (-r) r) := fun y hy =>
  isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hf y hy).deriv.trans (hg y hy).deriv.symm)
    (show (0 : ℝ) ∈ _ by constructor <;> linarith [hy.1, hy.2]) h0 hy

/-- The common form `a k / (2 * k + 2) ^ 2 * z ^ (2 * k + 2)` of the terms of all three series. -/
private def evenTerm (a : ℕ → ℝ) (z : ℝ) (k : ℕ) : ℝ := a k / (2 * k + 2) ^ 2 * z ^ (2 * k + 2)

private lemma summable_one_div_rpow : Summable fun k : ℕ => 1 / |(k : ℝ) + 1| ^ (3 / 2 : ℝ) :=
  (Real.summable_one_div_nat_add_rpow 1 _).2 (by norm_num)

/-- If `a k ^ 2 ≤ k + 1` for all `k` and `|z| ≤ 1`, then the norm of `evenTerm a z k` is at most the
`k`-th term of the convergent series in `summable_one_div_rpow`. -/
private lemma norm_evenTerm_le {a : ℕ → ℝ} (ha : ∀ k, a k ^ 2 ≤ k + 1) {z : ℝ} (hz : |z| ≤ 1)
    (k : ℕ) : ‖evenTerm a z k‖ ≤ 1 / |(k : ℝ) + 1| ^ (3 / 2 : ℝ) := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ k + 1 by positivity)
  rw [abs_of_pos (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_ofNat,
    evenTerm, norm_mul, norm_pow, norm_div, Real.norm_of_nonneg (sq_nonneg (2 * (k : ℝ) + 2))]
  calc _ ≤ √((k : ℝ) + 1) / (2 * k + 2) ^ 2 * 1 := by
        gcongr
        exacts [Real.abs_le_sqrt (ha k), pow_le_one₀ (abs_nonneg z) hz]
    _ ≤ _ := by
      rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

private lemma summable_evenTerm {a : ℕ → ℝ} (ha : ∀ k, a k ^ 2 ≤ k + 1) {z : ℝ} (hz : |z| ≤ 1) :
    Summable (evenTerm a z) :=
  .of_norm_bounded summable_one_div_rpow (norm_evenTerm_le ha hz)

private lemma continuousOn_tsum_evenTerm {a : ℕ → ℝ} (ha : ∀ k, a k ^ 2 ≤ k + 1) {f : ℝ → ℝ}
    {s : Set ℝ} (hf : ContinuousOn f s) (hf1 : ∀ x ∈ s, |f x| ≤ 1) :
    ContinuousOn (fun x => ∑' k, evenTerm a (f x) k) s :=
  continuousOn_tsum (fun k => by unfold evenTerm; fun_prop) summable_one_div_rpow
    fun k x hx => norm_evenTerm_le ha (hf1 x hx) k

/-- Let `a k ^ 2 ≤ k + 1` for all `k`. Let `f 0 = 0` and, for all `u` in `(-r, r)`, let `f` have
derivative `f' u` at `u`, with `|f u| < 1` and `(∑ a k * f u ^ (2 * k + 1)) * f' u = u`. Two
termwise integrations then show that the sum of `evenTerm a (f y)`, as a function of `y`, has
derivative `u ^ 2 / 2 / f u * f' u` at every `u` in `(-r, r)`, where division by `0` gives `0`. -/
private lemma hasDerivAt_tsum_evenTerm {a : ℕ → ℝ} (ha : ∀ k, a k ^ 2 ≤ k + 1) {f f' : ℝ → ℝ}
    {r : ℝ} (hf : ∀ u ∈ Set.Ioo (-r) r, HasDerivAt f (f' u) u)
    (hf1 : ∀ u ∈ Set.Ioo (-r) r, |f u| < 1) (hf0 : f 0 = 0)
    (h : ∀ u ∈ Set.Ioo (-r) r, (∑' k, a k * f u ^ (2 * k + 1)) * f' u = u) {u : ℝ}
    (hu : u ∈ Set.Ioo (-r) r) :
    HasDerivAt (fun y => ∑' k, evenTerm a (f y) k) (u ^ 2 / 2 / f u * f' u) u := by
  have ha1 (k : ℕ) : |a k| ≤ 2 * k + 1 := abs_le_of_sq_le_sq (by nlinarith [ha k]) (by positivity)
  have ha2 (k : ℕ) : |a k / (2 * k + 2)| ≤ 2 * k + 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 2), div_le_iff₀ (by positivity)]
    nlinarith [ha1 k, k.cast_nonneg (α := ℝ)]
  -- the first integration
  have h1 : ∑' k, a k / (2 * k + 2) * f u ^ (2 * k + 2) = u ^ 2 / 2 :=
    eqOn_of_hasDerivAt (g := fun y => y ^ 2 / 2)
      (fun y hy => (hasDerivAt_series 1 (fun k => by push_cast; field_simp; ring) ha1 (hf y hy)
        (hf1 y hy)).congr_deriv (h y hy))
      (fun y _ => ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by simp)) (by simp [hf0]) hu
  refine (hasDerivAt_series 1 (fun k => by push_cast; field_simp; ring) ha2 (hf u hu)
    (hf1 u hu)).congr_deriv ?_
  rw [← h1]
  congr 1
  rcases eq_or_ne (f u) 0 with h0 | h0
  · simp [h0]
  rw [eq_div_iff h0, ← tsum_mul_right]
  exact tsum_congr fun k => by ring

/-- The coefficients in the series in `sin u`, up to the factors `1 / (2 * k + 2) ^ 2`. -/
private def chapter9Entry23Coeff (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2) / ((2 * k + 1).factorial : ℝ)

private lemma factorialTerm_eq (u : ℝ) :
    chapter9Entry23FactorialTerm u = evenTerm chapter9Entry23Coeff (Real.sin u) := by
  funext k
  rw [chapter9Entry23FactorialTerm, evenTerm, chapter9Entry23Coeff]
  push_cast
  field_simp

private lemma coeff_nonneg (k : ℕ) : 0 ≤ chapter9Entry23Coeff k := by
  unfold chapter9Entry23Coeff
  apply div_nonneg (by positivity) (by positivity)

private lemma coeff_succ_mul (k : ℕ) :
    chapter9Entry23Coeff (k + 1) * (2 * k + 3) = chapter9Entry23Coeff k * (2 * k + 2) := by
  rw [chapter9Entry23Coeff, chapter9Entry23Coeff, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
    Nat.factorial_succ k, Nat.factorial_succ (2 * k + 1 + 1), Nat.factorial_succ (2 * k + 1)]
  push_cast
  field_simp
  ring

private lemma coeff_le_one (k : ℕ) : chapter9Entry23Coeff k ≤ 1 := by
  induction k with
  | zero => simp [chapter9Entry23Coeff]
  | succ k ih => nlinarith [coeff_succ_mul k, coeff_nonneg k]

private lemma sq_coeff_le (k : ℕ) : chapter9Entry23Coeff k ^ 2 ≤ k + 1 := by
  nlinarith [coeff_nonneg k, coeff_le_one k, k.cast_nonneg (α := ℝ)]

private lemma abs_sin_lt_one {u : ℝ} (hu : u ∈ Set.Ioo (-(π / 2)) (π / 2)) : |Real.sin u| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, Real.sin_sq]
  linarith [pow_pos (Real.cos_pos_of_mem_Ioo hu) 2]

/-- For `u` in `(-π / 2, π / 2)`, `(∑ c k * sin u ^ (2 * k + 1)) * cos u = u`, where `c k` is
`chapter9Entry23Coeff k`. Both sides are `0` at `u = 0`, and both have derivative `1`, the left side
by the recurrence `coeff_succ_mul`. -/
private lemma tsum_coeff_mul_cos {u : ℝ} (hu : u ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    (∑' k, chapter9Entry23Coeff k * Real.sin u ^ (2 * k + 1)) * Real.cos u = u := by
  refine eqOn_of_hasDerivAt
    (f := fun y => (∑' k, chapter9Entry23Coeff k * Real.sin y ^ (2 * k + 1)) * Real.cos y)
    (g := id) (fun y hy => ?_) (fun y _ => hasDerivAt_id y) (by simp) hu
  have hs := abs_sin_lt_one hy
  have hc (k : ℕ) : |chapter9Entry23Coeff k| ≤ 2 * k + 1 := by
    rw [abs_of_nonneg (coeff_nonneg k)]
    linarith [coeff_le_one k, k.cast_nonneg (α := ℝ)]
  have hc' (k : ℕ) : |chapter9Entry23Coeff k * (2 * k + 1)| ≤ 2 * k + 1 := by
    rw [abs_of_nonneg (mul_nonneg (coeff_nonneg k) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (coeff_le_one k)
  -- `S` is the sum of the series at `y`, and `D` that of its termwise derivative in `sin y`
  obtain ⟨S, hS⟩ := summable_series 1 hc hs
  obtain ⟨D, hD⟩ := summable_series 0 hc' hs
  have h1 : D - 1 = Real.sin y ^ 2 * D + Real.sin y * S := by
    simpa [chapter9Entry23Coeff] using ((hasSum_nat_add_iff' 1).2 hD).unique
      (((hD.mul_left (Real.sin y ^ 2)).add (hS.mul_left (Real.sin y))).congr_fun fun k => by
        push_cast
        linear_combination Real.sin y ^ (2 * k + 2) * coeff_succ_mul k)
  refine ((hasDerivAt_series 0 (by simp) hc' (Real.hasDerivAt_sin y) hs).mul
    (Real.hasDerivAt_cos y)).congr_deriv ?_
  rw [hD.tsum_eq, hS.tsum_eq]
  linear_combination h1 + D * Real.sin_sq_add_cos_sq y

/-- The series in `sin u` has derivative `u ^ 2 / 2 / sin u * cos u` at every `u` in
`(-π / 2, π / 2)`, where division by `0` gives `0`. -/
private lemma hasDerivAt_tsum_sin (u : ℝ) (hu : u ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun y => ∑' k, evenTerm chapter9Entry23Coeff (Real.sin y) k)
      (u ^ 2 / 2 / Real.sin u * Real.cos u) u :=
  hasDerivAt_tsum_evenTerm sq_coeff_le (fun y _ => Real.hasDerivAt_sin y)
    (fun _ => abs_sin_lt_one) Real.sin_zero (fun _ => tsum_coeff_mul_cos) hu

/-- The coefficients in the series in `tan x`, up to the factors `1 / (2 * j + 2) ^ 2`: the odd
harmonic numbers with alternating signs. -/
private def tanCoeff (j : ℕ) : ℝ := (-1) ^ j * chapter9OddHarmonic (j + 1)

private lemma leftTerm_eq (x : ℝ) :
    chapter9Entry23LeftTerm x = evenTerm tanCoeff (Real.tan x) := by
  funext j
  rw [chapter9Entry23LeftTerm, evenTerm, tanCoeff]
  push_cast
  ring

private lemma oddHarmonic_succ (n : ℕ) :
    chapter9OddHarmonic (n + 1)
      = chapter9OddHarmonic n + 1 / (((2 * n + 1 : ℕ)) : ℝ) := by
  unfold chapter9OddHarmonic
  rw [Finset.sum_range_succ]

/-- `O_n ^ 2 ≤ n` for the odd harmonic numbers `O_n = 1 + 1 / 3 + ... + 1 / (2 * n - 1)`. -/
private lemma sq_oddHarmonic_le (n : ℕ) : chapter9OddHarmonic n ^ 2 ≤ n := by
  induction n with
  | zero => simp [chapter9OddHarmonic]
  | succ n ih =>
    have h1 : chapter9OddHarmonic n ≤ n := le_of_abs_le <|
      abs_le_of_sq_le_sq (ih.trans (mod_cast Nat.le_self_pow two_ne_zero n)) n.cast_nonneg
    have h2 : (2 * n + 1 : ℝ) * (1 / (2 * n + 1)) = 1 := by field_simp
    have h3 : 0 < 1 / (2 * n + 1 : ℝ) := by positivity
    rw [oddHarmonic_succ]
    push_cast
    nlinarith

private lemma sq_tanCoeff_le (j : ℕ) : tanCoeff j ^ 2 ≤ j + 1 := by
  rw [tanCoeff, mul_pow, ← pow_mul, mul_comm j, pow_mul]
  simpa using sq_oddHarmonic_le (j + 1)

/-- For real `z` with `|z| < 1`, the Cauchy product of the series of `arctan z` and
`1 / (1 + z ^ 2)`. -/
private lemma tsum_tanCoeff {z : ℝ} (hz : |z| < 1) :
    ∑' j, tanCoeff j * z ^ (2 * j + 1) = Real.arctan z * (1 + z ^ 2)⁻¹ := by
  have h1 := Real.hasSum_arctan (by simpa using hz)
  have h2 := hasSum_geometric_of_norm_lt_one (ξ := -z ^ 2) (by simpa using hz)
  rw [← h1.tsum_eq, ← sub_neg_eq_add, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1.summable.norm h2.summable.norm]
  refine tsum_congr fun j => ?_
  rw [tanCoeff, chapter9OddHarmonic, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [Nat.add_sub_cancel_left, neg_pow (z ^ 2) m]
  ring

/-- The series in `tan x` has derivative `x ^ 2 / 2 / tan x * (1 / cos x ^ 2)` at every `x` in
`(-π / 4, π / 4)`, where division by `0` gives `0`. -/
private lemma hasDerivAt_tsum_tan (x : ℝ) (hx : x ∈ Set.Ioo (-(π / 4)) (π / 4)) :
    HasDerivAt (fun y => ∑' j, evenTerm tanCoeff (Real.tan y) j)
      (x ^ 2 / 2 / Real.tan x * (1 / Real.cos x ^ 2)) x := by
  have hI {y : ℝ} (hy : y ∈ Set.Ioo (-(π / 4)) (π / 4)) : y ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hcos {y : ℝ} (hy : y ∈ Set.Ioo (-(π / 4)) (π / 4)) := Real.cos_pos_of_mem_Ioo (hI hy)
  have htan (y : ℝ) (hy : y ∈ Set.Ioo (-(π / 4)) (π / 4)) : |Real.tan y| < 1 := by
    have h1 := Real.cos_pos_of_mem_Ioo (x := 2 * y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 := hcos hy
    rw [← sq_lt_one_iff_abs_lt_one, Real.tan_eq_sin_div_cos, div_pow, div_lt_one (by positivity)]
    linarith [Real.cos_two_mul' y]
  refine hasDerivAt_tsum_evenTerm sq_tanCoeff_le (fun y hy => Real.hasDerivAt_tan (hcos hy).ne')
    htan Real.tan_zero (fun y hy => ?_) hx
  rw [tsum_tanCoeff (htan y hy), Real.arctan_tan (hI hy).1 (hI hy).2,
    Real.inv_one_add_tan_sq (hcos hy).ne', mul_assoc, mul_one_div_cancel (pow_pos (hcos hy) 2).ne',
    mul_one]

/-- **Entry 23 of Chapter 9 of Ramanujan's notebooks.** For real $u$ and $k \ge 0$ let
$T_k(u) = \frac{2^{2k} (k!)^2 \sin^{2k+2} u}{(2k+1)! \, (2k+2)^2}$, and for $k \ge 1$ let
$O_k = 1 + \frac{1}{3} + \dots + \frac{1}{2k-1}$. Let $x$ be real with $|x| \le \pi/4$. Then the
series $\sum_{k \ge 1} \frac{(-1)^{k-1} O_k \tan^{2k} x}{(2k)^2}$, $\sum_{k \ge 0} T_k(x)$ and
$\sum_{k \ge 0} T_k(2x)$ converge absolutely, and

$$
\sum_{k \ge 1} \frac{(-1)^{k-1} O_k \tan^{2k} x}{(2k)^2} =
2 \sum_{k \ge 0} T_k(x) - \frac{1}{4} \sum_{k \ge 0} T_k(2x).
$$

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9,
Entry 23, p. 271.
-/
theorem ramanujan_part1_ch9_entry23_ramanujanpi2 (x : ℝ)
    (hx : |x| ≤ Real.pi / 4) :
    Summable (chapter9Entry23LeftTerm x) ∧
      Summable (chapter9Entry23FactorialTerm x) ∧
      Summable (chapter9Entry23FactorialTerm (2 * x)) ∧
      (∑' j : ℕ, chapter9Entry23LeftTerm x j) =
        2 * ∑' k : ℕ, chapter9Entry23FactorialTerm x k -
          (1 / 4 : ℝ) *
            ∑' k : ℕ, chapter9Entry23FactorialTerm (2 * x) k := by
  have hpi := Real.pi_pos
  have htan {y : ℝ} (hy : y ∈ Set.Icc (-(π / 4)) (π / 4)) : |Real.tan y| ≤ 1 :=
    Real.abs_tan_le_one_of_abs_le_pi_div_four (abs_le.2 hy)
  simp only [leftTerm_eq, factorialTerm_eq]
  refine ⟨summable_evenTerm sq_tanCoeff_le (htan (abs_le.1 hx)),
    summable_evenTerm sq_coeff_le (Real.abs_sin_le_one _),
    summable_evenTerm sq_coeff_le (Real.abs_sin_le_one _), ?_⟩
  -- Both sides are continuous on `[-π / 4, π / 4]`, so it suffices to compare their derivatives on
  -- `(-π / 4, π / 4)` and their values at `0`.
  let S (u : ℝ) := ∑' k, evenTerm chapter9Entry23Coeff (Real.sin u) k
  have hS : Continuous S := continuousOn_univ.1 (continuousOn_tsum_evenTerm sq_coeff_le
    Real.continuous_sin.continuousOn fun u _ => Real.abs_sin_le_one u)
  have hL := continuousOn_tsum_evenTerm sq_tanCoeff_le (Real.continuousOn_tan_Ioo.mono
    (Set.Icc_subset_Ioo (by linarith) (by linarith))) fun _ => htan
  refine (eqOn_of_hasDerivAt (g := fun y => 2 * S y - 1 / 4 * S (2 * y)) hasDerivAt_tsum_tan
    (fun y hy => ?_) (by simp [S, evenTerm])).of_subset_closure hL (by fun_prop)
    Set.Ioo_subset_Icc_self (closure_Ioo (by linarith)).ge (abs_le.1 hx)
  have hy' : y ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 := hasDerivAt_tsum_sin y hy'
  have h2 := hasDerivAt_tsum_sin (2 * y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ((h1.const_mul 2).sub ((h2.comp y (hasDerivAt_const_mul 2)).const_mul
    (1 / 4))).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  rcases eq_or_ne (Real.sin y) 0 with h0 | h0
  · simp [h0]
  have hc := (Real.cos_pos_of_mem_Ioo hy').ne'
  field_simp
  ring

end
end Entry23Ramanujanpi2
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end

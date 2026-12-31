/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry20Piseries1
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry21Piseries2

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import MathlibExt.Analysis.Ramanujan.SinSinc
import MathlibExt.Analysis.SpecialFunctions.ArcsinSquareSeries
import MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
import MathlibExt.Analysis.Ramanujan.CosDivSincIntegral

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.

This module proves `ramanujan_part1_ch9_entry22_chudnovsky`, Entry 22 on the
corrected range `0 ≤ x ≤ π / 4`.

The factorial series `∑' k, chapter9Entry23FactorialTerm u k` is a power series in `sin u`, and the
arcsine-square identity sums its termwise derivative. The central-binomial series is the integrated
arcsine series at `cos x`, differentiated by `hasDerivAt_arcsinIntegralSeries`. Hence the difference
of the two sides of Entry 22 has derivative zero on `(0, π / 4)`. At `x = 0` it vanishes: Entry 20
evaluates the factorial series at `π / 2`, and the integrated arcsine series at `1` is
`π / 2 * log 2`. By the fundamental theorem of calculus it vanishes on `[0, π / 4]`.

## References

* B. C. Berndt, *Ramanujan's Notebooks, Part I* (Springer, 1985), Chapter 9, Entry 22.
* The arcsine-square identity is `MetaMathlibExt.hasSum_arcsin_sq_div_two` in
  `MathlibExt.Analysis.SpecialFunctions.ArcsinSquareSeries`.
* Entry 20 is `Entry20Piseries1.ramanujan_part1_ch9_entry20_piseries1` in
  `MathlibExt.Analysis.Ramanujan.Part1Ch9Entry20Piseries1`.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry22Chudnovsky

open MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries

open scoped Nat Real BigOperators Interval
open Filter Finset Complex Topology MeasureTheory

open MathlibExt.Analysis.Ramanujan.SinSinc (norm_lt_one_and_ne_zero_of_mem_Ioo
  mem_pi_div_two_of_pi_div_four arcsin_cos_of_mem)
open MathlibExt.Analysis.Ramanujan.CosDivSincIntegral (arcsinIntegralSeries_one)

noncomputable section

def chapter9Chi3Term (j : ℕ) : ℝ :=
  1 / (((2 * j + 1 : ℕ) : ℝ) ^ 3)

def chapter9Chi3AtOne : ℝ :=
  ∑' j : ℕ, chapter9Chi3Term j

def chapter9Entry22CentralTerm (x : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) * Real.cos x ^ (2 * k + 1) /
    ((2 : ℝ) ^ (2 * k) * (((2 * k + 1 : ℕ) : ℝ) ^ 2))

def chapter9Entry23FactorialTerm (u : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2) *
      Real.sin u ^ (2 * k + 2) /
    (((2 * k + 1).factorial : ℝ) * (((2 * k + 2 : ℕ) : ℝ) ^ 2))

def chapter9Entry22LeftTerm (x : ℝ) (k : ℕ) : ℝ :=
  chapter9Entry23FactorialTerm x k +
    chapter9Entry23FactorialTerm (Real.pi / 2 - x) k

/-- **Odd reciprocal cubes in Entries 21 and 22.** The sequence $j \mapsto 1/(2j+1)^3$
($j = 0, 1, 2, \dots$) used in the statement of Entry 22 of Chapter 9 of Ramanujan's notebooks
is, by definition, the same sequence as the one used in Entry 21. -/
theorem chapter9Chi3Term_eq_entry21 :
    chapter9Chi3Term = Entry21Piseries2.chapter9Chi3Term := rfl

/-- **The sum of the odd reciprocal cubes in Entries 21 and 22.** The constant
$\sum_{j \ge 0} 1/(2j+1)^3$ used in the statement of Entry 22 of Chapter 9 of Ramanujan's
notebooks is, by definition, the same constant as the one used in Entry 21. -/
theorem chapter9Chi3AtOne_eq_entry21 :
    chapter9Chi3AtOne = Entry21Piseries2.chapter9Chi3AtOne := rfl

/-- **The factorial sine series term in Entries 20 and 22.** For real $u$ and $k \ge 0$, the
term $2^{2k} (k!)^2 \sin^{2k+2} u / \bigl((2k+1)! \, (2k+2)^2\bigr)$ used in the statement of
Entry 22 of Chapter 9 of Ramanujan's notebooks is, by definition, the same as the one used in
Entry 20. -/
theorem chapter9Entry23FactorialTerm_eq_entry20 :
    chapter9Entry23FactorialTerm = Entry20Piseries1.chapter9Entry23FactorialTerm := rfl

private lemma base2 : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 one_lt_two)

private lemma chi3_summable : Summable chapter9Chi3Term := by
  rw [chapter9Chi3Term_eq_entry21]
  exact (Entry21Piseries2.ramanujan_part1_ch9_entry21_piseries2 0 (by
    rw [abs_zero]
    positivity)).1

private lemma central_summable (x : ℝ) :
    Summable (chapter9Entry22CentralTerm x) :=
  (summable_arcsinIntegralSeries_term (Real.cos x) (Real.abs_cos_le_one x)).congr
    fun k => arcsinIntegralSeries_term_eq k _

private lemma factorial_summable (u : ℝ) (hu : |u| ≤ Real.pi / 2) :
    Summable (chapter9Entry23FactorialTerm u) := by
  rw [chapter9Entry23FactorialTerm_eq_entry20]
  exact (Entry20Piseries1.ramanujan_part1_ch9_entry20_piseries1 u hu).2.2.1

private def aCoeff (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2) /
    (((2 * k + 1).factorial : ℝ))

private lemma aCoeff_nonneg (k : ℕ) : 0 ≤ aCoeff k := by
  unfold aCoeff
  positivity

private lemma aCoeff_le_one (k : ℕ) : aCoeff k ≤ 1 := by
  unfold aCoeff
  exact Entry20Piseries1.two_pow_mul_factorial_sq_div_factorial_le_one k

-- The integrated factorial coefficient is the inverse central binomial coefficient
-- in the shared arcsine-square series.
private lemma e22_square_term_eq (y : ℝ) (m : ℕ) :
    aCoeff m * y ^ (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) =
      ((4 : ℝ) ^ m / (((m + 1).centralBinom : ℝ) * ((m : ℝ) + 1) ^ 2)) * y ^ (2 * m + 2) := by
  have hchoose : (m.centralBinom : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_choose_mul_factorial_mul_factorial m m)
    simpa only [Nat.cast_mul, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, pow_two, mul_assoc]
      using h
  have hrec := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ m)
  push_cast at hrec
  have hbinom : ((m + 1).centralBinom : ℝ) * ((m : ℝ) + 1) * (m.factorial : ℝ) ^ 2 =
      2 * ((2 * m + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    linear_combination (m.factorial : ℝ) ^ 2 * hrec + 2 * (2 * (m : ℝ) + 1) * hchoose
  have hb : ((m + 1).centralBinom : ℝ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (m + 1)
  have hf : ((2 * m + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * m + 1)
  unfold aCoeff
  rw [pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num]
  push_cast
  field_simp
  linear_combination y ^ (2 * m + 2) * hbinom

private def e22S (t : ℝ) : ℝ :=
  ∑' m : ℕ, aCoeff m * t ^ (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ^ 2

private lemma e22_factorial_eq_aCoeff (u : ℝ) (m : ℕ) :
    chapter9Entry23FactorialTerm u m
      = aCoeff m * Real.sin u ^ (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ^ 2 := by
  unfold chapter9Entry23FactorialTerm aCoeff
  ring

private lemma e22S_sin_eq_tsum (u : ℝ) :
    e22S (Real.sin u) = ∑' m : ℕ, chapter9Entry23FactorialTerm u m := by
  unfold e22S
  congr 1
  funext m
  rw [e22_factorial_eq_aCoeff]

private lemma e22S_hasDerivAt_arcsin_sq {y : ℝ} (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
    HasDerivAt e22S (Real.arcsin y ^ 2 / (2 * y)) y := by
  obtain ⟨r, hyr, hr1⟩ := exists_between hy
  have hterm (m : ℕ) (z : ℝ) :
      HasDerivAt (fun s : ℝ => aCoeff m * s ^ (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ^ 2)
        (aCoeff m * z ^ (2 * m + 1) / ((2 * m + 2 : ℕ) : ℝ)) z := by
    refine (((hasDerivAt_pow (2 * m + 2) z).const_mul (aCoeff m)).div_const _).congr_deriv ?_
    rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    field_simp
  have hbound (m : ℕ) (z : ℝ) (hz : z ∈ Metric.ball 0 r) :
      ‖aCoeff m * z ^ (2 * m + 1) / ((2 * m + 2 : ℕ) : ℝ)‖ ≤ r ^ m := by
    rw [mem_ball_zero_iff] at hz
    have hm : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 2)
    rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (aCoeff_nonneg m), Real.norm_natCast]
    calc _ ≤ 1 * ‖z‖ ^ (2 * m + 1) / 1 := by gcongr; exact aCoeff_le_one m
      _ = ‖z‖ ^ (2 * m + 1) := by rw [one_mul, div_one]
      _ ≤ ‖z‖ ^ m := pow_le_pow_of_le_one (norm_nonneg _) (hz.trans hr1).le (by omega)
      _ ≤ r ^ m := by gcongr
  have hS := hasDerivAt_tsum_of_isPreconnected
    (summable_geometric_of_lt_one ((norm_nonneg y).trans hyr.le) hr1) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun m z _ => hterm m z) hbound
    (Metric.mem_ball_self ((norm_nonneg y).trans_lt hyr)) (by simp) (mem_ball_zero_iff.2 hyr)
  have hA := (MetaMathlibExt.hasSum_arcsin_sq_div_two hy).congr_fun (e22_square_term_eq y)
  refine hS.congr_deriv ?_
  rw [show Real.arcsin y ^ 2 / (2 * y) = Real.arcsin y ^ 2 / 2 * y⁻¹ by ring, ← hA.tsum_eq,
    ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [pow_succ y (2 * m + 1)]
  field_simp

private lemma e22S_zero : e22S 0 = 0 := by
  simp [e22S]

private lemma e22S_continuousOn : ContinuousOn e22S (Set.Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum (fun m => by fun_prop) base2 fun m x hx => ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg (aCoeff_nonneg m),
    Real.norm_natCast]
  calc _ ≤ 1 * 1 / ((m : ℝ) + 1) ^ 2 := by
        gcongr
        · exact aCoeff_le_one m
        · exact pow_le_one₀ (norm_nonneg _) (abs_le.2 hx)
        · push_cast; linarith [m.cast_nonneg (α := ℝ)]
    _ = _ := by rw [one_mul]

private lemma e22F_cos_eq_tsum (x : ℝ) :
    arcsinIntegralSeries (Real.cos x) = ∑' k : ℕ, chapter9Entry22CentralTerm x k := by
  unfold arcsinIntegralSeries chapter9Entry22CentralTerm
  congr 1
  funext k
  unfold centralBinomialCoeff
  ring

private def e22H (x : ℝ) : ℝ :=
  (e22S (Real.sin x) + e22S (Real.cos x))
    - (-(Real.pi ^ 2 / 8) * Real.log (2 * Real.cos x)
      + Real.pi / 2 * arcsinIntegralSeries (Real.cos x)
      + (1 / 4 : ℝ) * e22S (Real.sin (2 * x))
      - (1 / 2 : ℝ) * chapter9Chi3AtOne)

/-- If `g` has derivative `g'` at `x` and `g x = sin θ` with `θ ∈ (0, π / 2)`, then
`y ↦ e22S (g y)` has derivative `θ ^ 2 / (2 * g x) * g'` at `x`. -/
private lemma e22S_comp_hasDerivAt {g : ℝ → ℝ} {g' x θ : ℝ} (hg : HasDerivAt g g' x)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (h : g x = Real.sin θ) :
    HasDerivAt (fun y => e22S (g y)) (θ ^ 2 / (2 * g x) * g') x := by
  have hnorm := norm_lt_one_and_ne_zero_of_mem_Ioo hθ
  rw [← h] at hnorm
  have hS := e22S_hasDerivAt_arcsin_sq hnorm.1 hnorm.2.2.1
  have harcsin : Real.arcsin (g x) = θ := by
    rw [h, Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le]
  rw [harcsin] at hS
  exact hS.comp x hg

private lemma e22H_hasDerivAt_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt e22H 0 x := by
  have hmem := mem_pi_div_two_of_pi_div_four hx
  have hcompl : Real.pi / 2 - x ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [hmem.1.2], by linarith [hx.1]⟩
  obtain ⟨-, hcos_lt, hsin_ne, hcos_ne⟩ := norm_lt_one_and_ne_zero_of_mem_Ioo hmem.1
  have hSsin := e22S_comp_hasDerivAt (Real.hasDerivAt_sin x) hmem.1 rfl
  have hScos := e22S_comp_hasDerivAt (Real.hasDerivAt_cos x) hcompl (Real.sin_pi_div_two_sub x).symm
  have hSsin2 := e22S_comp_hasDerivAt
    ((Real.hasDerivAt_sin (2 * x)).comp x (hasDerivAt_const_mul 2)) hmem.2 rfl
  have hFcos := (hasDerivAt_arcsinIntegralSeries hcos_lt hcos_ne).comp x (Real.hasDerivAt_cos x)
  have hlog := ((Real.hasDerivAt_cos x).const_mul 2).log (mul_ne_zero two_ne_zero hcos_ne)
  refine ((hSsin.add hScos).sub ((((hlog.const_mul (-(Real.pi ^ 2 / 8))).add
    (hFcos.const_mul (Real.pi / 2))).add (hSsin2.const_mul (1 / 4))).sub_const
      ((1 / 2 : ℝ) * chapter9Chi3AtOne))).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [arcsin_cos_of_mem hx, Real.sin_two_mul, Real.cos_two_mul']
  field_simp
  ring

private lemma e22H_continuousOn : ContinuousOn e22H (Set.Icc 0 (Real.pi / 4)) := by
  have hSsin := e22S_continuousOn.comp_continuous Real.continuous_sin Real.sin_mem_Icc
  have hScos := e22S_continuousOn.comp_continuous Real.continuous_cos Real.cos_mem_Icc
  have hFcos := continuousOn_arcsinIntegralSeries.comp_continuous Real.continuous_cos
    Real.cos_mem_Icc
  have hlog : ContinuousOn (fun x : ℝ => Real.log (2 * Real.cos x)) (Set.Icc 0 (Real.pi / 4)) :=
    ContinuousOn.log (by fun_prop) fun x hx => (mul_pos two_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)).ne'
  exact (hSsin.add hScos).continuousOn.sub ((((hlog.const_mul _).add
    (hFcos.const_mul _).continuousOn).add
      ((hSsin.comp (continuous_const_mul 2)).const_mul _).continuousOn).sub continuousOn_const)

open Entry20Piseries1 (chapter9CosineFourierThreeTerm chapter9Entry20LogTerm
  chapter9SineFourierTwoTerm chapter9ZetaThree chapter9ZetaThreeTerm) in
/-- `e22S 1` is the factorial series at `π / 2`; Entry 20 gives its value. -/
private lemma e22S_one_value :
    e22S 1 = Real.pi ^ 2 / 8 * Real.log 2 -
      (1 / 2 : ℝ) * chapter9Chi3AtOne := by
  obtain ⟨-, hzeta, -, -, hcos, h⟩ := Entry20Piseries1.ramanujan_part1_ch9_entry20_piseries1
    (Real.pi / 2) (abs_of_pos Real.pi_div_two_pos).le
  have harg (j : ℕ) : 2 * ((j + 1 : ℕ) : ℝ) * (Real.pi / 2) = (j + 1 : ℕ) * Real.pi := by ring
  have hlog : chapter9Entry20LogTerm (Real.pi / 2) = Real.pi ^ 2 / 8 * Real.log 2 := by
    unfold chapter9Entry20LogTerm
    rw [ite_eq_right Real.pi_div_two_pos.ne', Real.sin_pi_div_two, mul_one, abs_two]
    ring
  have hsinTerm (j : ℕ) : chapter9SineFourierTwoTerm (Real.pi / 2) j = 0 := by
    change Real.sin (2 * ((j + 1 : ℕ) : ℝ) * (Real.pi / 2)) / _ = 0
    rw [harg, Real.sin_nat_mul_pi, zero_div]
  have hcosTerm (j : ℕ) : chapter9CosineFourierThreeTerm (Real.pi / 2) j =
      (-1) ^ (j + 1) * chapter9ZetaThreeTerm j := by
    change Real.cos (2 * ((j + 1 : ℕ) : ℝ) * (Real.pi / 2)) / _ = _ * (1 / _)
    rw [harg, Real.cos_nat_mul_pi, mul_one_div]
  have heven (k : ℕ) : chapter9CosineFourierThreeTerm (Real.pi / 2) (2 * k) -
      chapter9ZetaThreeTerm (2 * k) = -2 * chapter9Chi3Term k := by
    rw [hcosTerm, Odd.neg_one_pow ⟨k, rfl⟩]
    change -1 * chapter9Chi3Term k - chapter9Chi3Term k = _
    ring
  have hodd (k : ℕ) : chapter9CosineFourierThreeTerm (Real.pi / 2) (2 * k + 1) -
      chapter9ZetaThreeTerm (2 * k + 1) = 0 := by
    rw [hcosTerm, Even.neg_one_pow ⟨k + 1, by ring⟩, one_mul, sub_self]
  have hsplit : ∑' j : ℕ, chapter9CosineFourierThreeTerm (Real.pi / 2) j - chapter9ZetaThree =
      -2 * chapter9Chi3AtOne + 0 :=
    (hcos.hasSum.sub hzeta.hasSum).unique (HasSum.even_add_odd
      ((chi3_summable.hasSum.mul_left (-2)).congr_fun heven) (hasSum_zero.congr_fun hodd))
  have hS := e22S_sin_eq_tsum (Real.pi / 2)
  rw [Real.sin_pi_div_two, chapter9Entry23FactorialTerm_eq_entry20, h, hlog] at hS
  simp only [hsinTerm, tsum_zero] at hS
  linarith

private lemma e22H_zero : e22H 0 = 0 := by
  unfold e22H
  rw [Real.sin_zero, Real.cos_zero, e22S_zero, e22S_one_value, arcsinIntegralSeries_one]
  norm_num
  rw [e22S_zero]
  ring

private lemma e22H_eq_zero (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 4) :
    e22H x = 0 := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
    (e22H_continuousOn.mono (Set.Icc_subset_Icc_right hx))
    (fun u hu => e22H_hasDerivAt_zero ⟨hu.1, hu.2.trans_le hx⟩)
    (continuous_const.intervalIntegrable 0 x)
  simpa [e22H_zero] using hFTC.symm

/-- **Entry 22 of Chapter 9 of Ramanujan's notebooks.** For real $u$ and $k \ge 0$ let
$T_k(u) = \frac{2^{2k} (k!)^2 \sin^{2k+2} u}{(2k+1)! \, (2k+2)^2}$. Let $x$ be real with
$0 \le x \le \pi/4$. Then $2 \cos x > 0$, the series $\sum_{j \ge 0} \frac{1}{(2j+1)^3}$,
$\sum_{k \ge 0} \bigl(T_k(x) + T_k(\pi/2 - x)\bigr)$,
$\sum_{k \ge 0} \frac{\binom{2k}{k} \cos^{2k+1} x}{2^{2k} (2k+1)^2}$ and $\sum_{k \ge 0} T_k(2x)$
converge absolutely, and

$$
\sum_{k \ge 0} \bigl(T_k(x) + T_k(\pi/2 - x)\bigr) = -\frac{\pi^2}{8} \log(2 \cos x) +
\frac{\pi}{2} \sum_{k \ge 0} \frac{\binom{2k}{k} \cos^{2k+1} x}{2^{2k} (2k+1)^2} +
\frac{1}{4} \sum_{k \ge 0} T_k(2x) - \frac{1}{2} \sum_{j \ge 0} \frac{1}{(2j+1)^3}.
$$

Proof: Differentiate the factorial and central-binomial series termwise, evaluate
the factorial series at $\pi/2$ by Entry 20, and finish
by the fundamental theorem of calculus. This follows Berndt's Entries 20–23 and
Lehmer's arcsine series.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9,
Entry 22, pp. 270–271. The printed range `0 ≤ x ≤ π / 2` is false. This target
uses `0 ≤ x ≤ π / 4`, the range supported by the source proof's substitution
of `2 * x` into Entry 20; the endpoint remains an explicit proof obligation.
-/
theorem ramanujan_part1_ch9_entry22_chudnovsky (x : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 4) :
    0 < 2 * Real.cos x ∧
      Summable chapter9Chi3Term ∧
      Summable (chapter9Entry22LeftTerm x) ∧
      Summable (chapter9Entry22CentralTerm x) ∧
      Summable (chapter9Entry23FactorialTerm (2 * x)) ∧
      (∑' k : ℕ, chapter9Entry22LeftTerm x k) =
        -(Real.pi ^ 2 / 8) * Real.log (2 * Real.cos x) +
          Real.pi / 2 * ∑' k : ℕ, chapter9Entry22CentralTerm x k +
          (1 / 4 : ℝ) *
            ∑' k : ℕ, chapter9Entry23FactorialTerm (2 * x) k -
          (1 / 2 : ℝ) * chapter9Chi3AtOne := by
  have hpi := Real.pi_pos
  have hfac_x := factorial_summable x (abs_le.2 ⟨by linarith, by linarith⟩)
  have hfac_compl := factorial_summable (Real.pi / 2 - x) (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩), chi3_summable,
    hfac_x.add hfac_compl, central_summable x,
    factorial_summable (2 * x) (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
  rw [show ∑' k, chapter9Entry22LeftTerm x k = _ from hfac_x.tsum_add hfac_compl]
  have hScos : e22S (Real.cos x) =
      ∑' k : ℕ, chapter9Entry23FactorialTerm (Real.pi / 2 - x) k := by
    rw [← Real.sin_pi_div_two_sub x]
    exact e22S_sin_eq_tsum _
  have hH := e22H_eq_zero x hx0 hx
  unfold e22H at hH
  rw [e22S_sin_eq_tsum x, hScos, e22F_cos_eq_tsum x,
    e22S_sin_eq_tsum (2 * x)] at hH
  exact sub_eq_zero.mp hH

end
end Entry22Chudnovsky
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end

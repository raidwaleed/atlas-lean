/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.Freedman
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bennett's one-step moment generating function bound

For $b > 0$ and $u \le b$, $e^u - 1 - u \le \frac{u^2}{b^2}(e^b - 1 - b)$, because
$u \mapsto (e^u - 1 - u)/u^2$ (with value $1/2$ at $0$) is nondecreasing. Hence a
square-integrable real random variable $X$ on a probability space with $X \le b$ almost surely,
$\mathbb{E}[X] \le 0$ and $\mathbb{E}[X^2] \le v$ has
$\mathbb{E}[e^{tX}] \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$ for every $t \ge 0$; the same
holds for a discrete distribution on any outcome type, with $X \le b$ on its support, a convergent
second-moment series and the expectations taken as sums (`bennett_one_step_mgf_bound`).

The scalar inequality is `MeasureTheory.Freedman.exp_jump_le` at tilt $1$, and the probability
space bound is the argument of `ProbabilityTheory.integral_exp_le_of_le` (in
`MathlibExt/Probability/Concentration/BennettInequality.lean`): the conditional bound
`MeasureTheory.Freedman.condExp_exp_jump` at the trivial σ-algebra, then $1 + y \le e^y$.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*, Journal of
  the American Statistical Association 57 (1962) (not read; unverified).
* D. A. Freedman, *On tail probabilities for martingales*, The Annals of Probability 3 (1975)
  (not read; unverified).
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

universe w

/-- The remainder factor $\int_0^1 (1 - s) e^{su}\,ds$, equal to $(e^u - 1 - u)/u^2$ off $0$. -/
private noncomputable def bennettRem (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (1 - s) * exp (s * u)

private lemma bennettRem_eq (u : ℝ) : u ^ 2 * bennettRem u = exp u - 1 - u := by
  let F (s : ℝ) := (1 + (1 - s) * u) * exp (s * u)
  have der (s : ℝ) : HasDerivAt F (u ^ 2 * ((1 - s) * exp (s * u))) s := by
    unfold F
    convert (((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const u).const_add 1).mul
      (((hasDerivAt_id s).mul_const u).exp)) using 1
    all_goals try funext z
    all_goals simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    ring_nf
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ der s)
    (a := (0 : ℝ)) (b := (1 : ℝ))
    ((by fun_prop : Continuous (fun s : ℝ ↦ u ^ 2 * ((1 - s) * exp (s * u)))).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at eq
  change u ^ 2 * bennettRem u = _ at eq
  simpa [F, sub_sub] using eq

private lemma bennettRem_mono : Monotone bennettRem := by
  intro x y h
  apply intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous (fun s : ℝ ↦ (1 - s) * exp (s * x))).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun s : ℝ ↦ (1 - s) * exp (s * y))).intervalIntegrable ..)
  intro s hs
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs.1))
    (sub_nonneg.mpr hs.2)

private lemma bennettRem_zero : bennettRem 0 = 1 / 2 := by
  simp only [bennettRem, mul_zero, exp_zero, mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma bennettRem_eq_ite :
    (fun u : ℝ ↦ if u = 0 then 1 / 2 else (exp u - 1 - u) / u ^ 2) = bennettRem := by
  funext u
  split_ifs with hu
  · rw [hu, bennettRem_zero]
  · rw [div_eq_iff (pow_ne_zero 2 hu), ← bennettRem_eq]
    ring

/-- **Bennett's one-step moment generating function bound.** Four claims, as one conjunction.

1. The function $u \mapsto (e^u - 1 - u)/u^2$, extended by its limit $1/2$ at $u = 0$, is
   nondecreasing on $\mathbb{R}$. (Lean's `x / 0 = 0` would give the value $0$ at $u = 0$, which
   is not monotone, so the value at $0$ is set explicitly.)
2. For every $b > 0$ and every real $u \le b$,
   $e^u - 1 - u \le \frac{u^2}{b^2}(e^b - 1 - b)$.
3. Let $X$ be a real random variable on a probability space with finite second moment
   (`MemLp X 2 μ`, which includes almost-everywhere strong measurability), $X \le b$ almost
   surely for some $b > 0$, $\mathbb{E}[X] \le 0$ and $\mathbb{E}[X^2] \le v$. Then for every
   $t \ge 0$, $\mathbb{E}[e^{tX}] \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$.
4. The same for a discrete distribution `p : PMF α` on an arbitrary type `α` (countable or not,
   no σ-algebra needed), with expectations the sums $\sum_a p(a) f(a)$: if $b > 0$, $X(a) \le b$
   for every $a$ in the support of $p$, the series $\sum_a p(a) X(a)^2$ converges,
   $\sum_a p(a) X(a) \le 0$ and $\sum_a p(a) X(a)^2 \le v$, then for every $t \ge 0$,
   $\sum_a p(a) e^{tX(a)} \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$. Convergence of
   $\sum_a p(a) X(a)^2$ is assumed because Lean's sum of a divergent series is $0$; the series
   $\sum_a p(a) X(a)$ and $\sum_a p(a) e^{tX(a)}$ then converge.

Part 1 is proved from the integral form $\int_0^1 (1 - s) e^{su}\,ds$ of the quotient, as for
`MeasureTheory.Freedman.exp_jump_le`; part 2 is `MeasureTheory.Freedman.exp_jump_le` at tilt $1$;
part 3 follows the argument of `ProbabilityTheory.integral_exp_le_of_le`, carried out here
from `MeasureTheory.Freedman.condExp_exp_jump`; part 4 sums
`MeasureTheory.Freedman.exp_jump_le` against the weights.

Source: in substance, G. Bennett, *Probability inequalities for the sum of independent random
variables*, Journal of the American Statistical Association 57 (1962) (not read; unverified);
D. A. Freedman, *On tail probabilities for martingales*, The Annals of Probability 3 (1975) (not
read; unverified). Part 4 and the explicit value at $0$ in part 1 are derived here. -/
theorem bennett_one_step_mgf_bound :
    Monotone (fun u : ℝ ↦ if u = 0 then 1 / 2 else (exp u - 1 - u) / u ^ 2) ∧
    (∀ b u : ℝ, 0 < b → u ≤ b → exp u - 1 - u ≤ u ^ 2 / b ^ 2 * (exp b - 1 - b)) ∧
    (∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
        (b v t : ℝ), MemLp X 2 μ → 0 < b → (∀ᵐ ω ∂μ, X ω ≤ b) → μ[X] ≤ 0 →
        μ[fun ω ↦ X ω ^ 2] ≤ v → 0 ≤ t →
        μ[fun ω ↦ exp (t * X ω)] ≤ exp (v / b ^ 2 * (exp (t * b) - 1 - t * b))) ∧
    (∀ {α : Type w} (p : PMF α) (X : α → ℝ) (b v t : ℝ), 0 < b → (∀ a ∈ p.support, X a ≤ b) →
        Summable (fun a ↦ (p a).toReal * X a ^ 2) → ∑' a, (p a).toReal * X a ≤ 0 →
        ∑' a, (p a).toReal * X a ^ 2 ≤ v → 0 ≤ t →
        ∑' a, (p a).toReal * exp (t * X a) ≤ exp (v / b ^ 2 * (exp (t * b) - 1 - t * b))) := by
  refine ⟨bennettRem_eq_ite ▸ bennettRem_mono, ?_, ?_, ?_⟩
  · intro b u hb hu
    have h := Freedman.exp_jump_le (t := 1) hb zero_le_one hu
    simp only [one_mul, Freedman.coefficient] at h
    have : u ^ 2 / b ^ 2 * (exp b - 1 - b) = (exp b - 1 - b) / b ^ 2 * u ^ 2 := by ring
    rw [this]
    linarith
  · intro Ω _ μ _ X b v t hX hb hcap hmean hvar ht
    have hc0 : 0 ≤ Freedman.coefficient b t :=
      div_nonneg (by linarith [add_one_le_exp (t * b)]) (sq_nonneg _)
    -- The conditional bound at the trivial σ-algebra, where conditional means are means.
    have hle := Freedman.condExp_exp_jump (m := ⊥) bot_le hX
      (by rw [condExp_bot]; exact ae_of_all _ fun _ ↦ hmean) hb ht hcap
    simp only [condExp_bot] at hle
    obtain ⟨ω, hω⟩ := hle.exists
    calc μ[fun ω ↦ exp (t * X ω)] ≤ 1 + Freedman.coefficient b t * μ[fun ω ↦ X ω ^ 2] := hω
      _ ≤ Freedman.coefficient b t * v + 1 := by nlinarith
      _ ≤ exp (Freedman.coefficient b t * v) := add_one_le_exp _
      _ = exp (v / b ^ 2 * (exp (t * b) - 1 - t * b)) := by
        rw [Freedman.coefficient]
        ring_nf
  · intro α p X b v t hb hcap hsq hmean hvar ht
    set c := Freedman.coefficient b t with hc
    have hc0 : 0 ≤ c := div_nonneg (by linarith [add_one_le_exp (t * b)]) (sq_nonneg _)
    set w : α → ℝ := fun a ↦ (p a).toReal with hw
    have hw0 (a : α) : 0 ≤ w a := ENNReal.toReal_nonneg
    have hws : Summable w := ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
    have hw1 : ∑' a, w a = 1 := by
      rw [hw, ← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
    -- Off the support the weight vanishes.
    have hoff (a : α) (ha : a ∉ p.support) : w a = 0 := by
      rw [PMF.mem_support_iff, not_not] at ha
      simp [hw, ha]
    have hlin : Summable (fun a ↦ w a * X a) := by
      refine Summable.of_norm_bounded (hws.add hsq) fun a ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 a)]
      have : |X a| ≤ 1 + X a ^ 2 := by nlinarith [abs_nonneg (X a), sq_abs (X a)]
      have := mul_le_mul_of_nonneg_left this (hw0 a)
      linarith
    have hexp : Summable (fun a ↦ w a * exp (t * X a)) := by
      refine Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hw0 a) (exp_pos _).le)
        (fun a ↦ ?_) (hws.mul_right (exp (t * b)))
      by_cases ha : a ∈ p.support
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hcap a ha) ht))
          (hw0 a)
      · simp [hoff a ha]
    have hpt (a : α) : w a * exp (t * X a) ≤ w a + t * (w a * X a) + c * (w a * X a ^ 2) := by
      by_cases ha : a ∈ p.support
      · have := mul_le_mul_of_nonneg_left (Freedman.exp_jump_le hb ht (hcap a ha)) (hw0 a)
        linarith
      · simp [hoff a ha]
    have hmaj : Summable (fun a ↦ w a + t * (w a * X a) + c * (w a * X a ^ 2)) :=
      (hws.add (hlin.mul_left t)).add (hsq.mul_left c)
    calc ∑' a, w a * exp (t * X a)
        ≤ ∑' a, (w a + t * (w a * X a) + c * (w a * X a ^ 2)) := hexp.tsum_le_tsum hpt hmaj
      _ = 1 + t * ∑' a, w a * X a + c * ∑' a, w a * X a ^ 2 := by
        rw [(hws.add (hlin.mul_left t)).tsum_add (hsq.mul_left c), hws.tsum_add (hlin.mul_left t),
          tsum_mul_left, tsum_mul_left, hw1]
      _ ≤ c * v + 1 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hmean]
      _ ≤ exp (c * v) := add_one_le_exp _
      _ = exp (v / b ^ 2 * (exp (t * b) - 1 - t * b)) := by
        rw [hc, Freedman.coefficient]
        ring_nf

end ProbabilityTheory

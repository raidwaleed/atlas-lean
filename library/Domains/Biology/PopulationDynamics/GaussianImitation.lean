/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.PairwiseComparisonRanking
public import MathlibExt.Probability.Distributions.GaussianErf
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
**A rank reversal for Gaussian imitation.** With adoption probability
$f(x)=(1+\operatorname{erf}(x))/2$, the same four-player game favors different mutants under
weak and strong selection. The proof compares the linear behavior of the log odds at zero
with their quadratic growth at infinity.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Results, Figure 2; Supplement, §3)][wuEtAl2013weak] (not read; unverified).
The four-player example and its asymptotic coefficients are derived here.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.GaussianImitation

open ProbabilityTheory Filter Set Real Finset
open scoped Topology

/-- **Gaussian imitation probability.** A payoff difference scaled by the intensity of selection
has adoption probability $f(x)=(1+\operatorname{erf}(x))/2$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Figure 2; Supplement, §3)][wuEtAl2013weak] (not read; unverified). -/
noncomputable def gaussianImitation (x : ℝ) : ℝ := (1 + erf x) / 2

private lemma prob_pos (x : ℝ) : 0 < gaussianImitation x := by
  have h := (erf_mem_Icc (x - 1)).1.trans_lt (strictMono_erf (sub_lt_self x one_pos))
  unfold gaussianImitation
  linarith

private lemma prob_deriv (x : ℝ) : HasDerivAt gaussianImitation (exp (-x ^ 2) / √π) x := by
  unfold gaussianImitation
  convert ((hasDerivAt_erf x).const_add 1).div_const 2 using 1
  ring

private lemma prob_top : Tendsto (fun x => gaussianImitation x) atTop (𝓝 1) := by
  simpa [gaussianImitation] using (tendsto_erf_atTop.const_add 1).div_const 2

private lemma prob_neg_top : Tendsto (fun x => gaussianImitation (-x)) atTop (𝓝 0) := by
  convert (tendsto_erf_atTop.neg.const_add 1).div_const 2 using 1
  · simp [gaussianImitation, erf_neg]
  · norm_num

private lemma tail_equiv : Tendsto (fun x => gaussianImitation (-x) / (exp (-x ^ 2) / x))
    atTop (𝓝 (1 / (2 * √π))) := by
  have hsq := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq
  have hden := ((tendsto_const_nhds (x := (2 : ℝ))).add hi).const_mul (√π)
  have hlim := hden.inv₀ (by positivity : √π * (2 + 0) ≠ 0)
  apply HasDerivAt.lhopital_zero_atTop_on_Ioi (a := 0)
    (f' := fun x => -exp (-x ^ 2) / √π) (g' := fun x => -exp (-x ^ 2) * (2 + (x ^ 2)⁻¹))
  · intro x _
    simpa [Function.comp_def, neg_div] using (prob_deriv (-x)).comp x (hasDerivAt_neg x)
  · intro x hx
    have hd := (((hasDerivAt_id x).pow 2).neg.exp).div (hasDerivAt_id x) hx.ne'
    convert hd using 1
    · rfl
    · dsimp
      field_simp [hx.ne']
      ring
  · intro x _
    exact mul_ne_zero (neg_ne_zero.mpr (exp_ne_zero _)) (by positivity)
  · exact prob_neg_top
  · simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hsq)).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · apply (show Tendsto (fun x : ℝ => (√π * (2 + (x ^ 2)⁻¹))⁻¹) atTop
        (𝓝 (1 / (2 * √π))) by simpa [Function.comp_def, one_div, mul_comm] using hlim).congr
    intro x
    field_simp

private noncomputable def odds (x : ℝ) : ℝ :=
  log (gaussianImitation x) - log (gaussianImitation (-x))

-- L'Hôpital gives $f(-x) \sim e^{-x^2}/(2x\sqrt\pi)$. Taking logarithms isolates
-- the quadratic exponent; the remaining $\log x$ and bounded terms are negligible.

private lemma odds_top : Tendsto (fun x => odds x / x ^ 2) atTop (𝓝 1) := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
  have hlogs := (prob_top.log one_ne_zero).sub (tail_equiv.log (by positivity))
  have hsmall : Tendsto (fun x : ℝ => log x / x ^ 2) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
  have hlim := (((hlogs.mul hi).add hsmall).const_add 1)
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) by simpa using hlim).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [log_div (prob_pos _).ne' (div_ne_zero (exp_ne_zero _) hx.ne'),
    log_div (exp_ne_zero _) hx.ne', log_exp, odds]
  field_simp [hx.ne']
  ring

private lemma odds_slope : HasDerivAt odds (4 / √π) 0 := by
  have hp := (prob_deriv 0).log (prob_pos 0).ne'
  have hd := hp.sub (hp.comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)
  convert hd using 1
  · rfl
  · simp [gaussianImitation, erf_zero]
    ring

open Domains.Biology.Ecology.PairwiseComparisonRanking

/-- **A four-player payoff difference.** Four individuals play together without replacement.
Against $k$ co-players of type one, its payoff is $a_k$ with $a=(2,-1,-5/4,0)$, while type two
always receives zero. Thus the interior payoff differences are $(2,-1,-5/4)$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Methods; Figure 2)][wuEtAl2013weak] (not read; unverified), for the finite
group-game convention. The payoff vector and the three differences are derived here. -/
noncomputable def fourPlayerAdvantage : ℕ → ℝ := groupAdvantage 4 4 ![2, -1, -5/4, 0] 0

private lemma advantages : fourPlayerAdvantage 1 = 2 ∧ fourPlayerAdvantage 2 = -1 ∧
    fourPlayerAdvantage 3 = -(5 / 4) := by
  norm_num [fourPlayerAdvantage, groupAdvantage, Fin.sum_univ_succ, hypergeometricReal, Nat.choose]

/-- **Gaussian log fixation odds in the four-player game.** With four individuals and payoff
advantage $\Delta=(2,-1,-5/4)$ at the interior counts, this is
$L(\beta)=\log(\rho_{12}(\beta)/\rho_{21}(\beta))$, where each fixation probability starts
from one mutant, using Gaussian imitation.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Supplement, §§2–3)][wuEtAl2013weak] (not read; unverified), for single-mutant
fixation and error-function imitation. The four-player specialization is derived here. -/
noncomputable def fourPlayerLogOdds (β : ℝ) : ℝ :=
  log (fixation gaussianImitation β 4 fourPlayerAdvantage /
    fixation gaussianImitation β 4 (fun k => -fourPlayerAdvantage (4 - k)))

private lemma logOdds_formula (β : ℝ) : fourPlayerLogOdds β =
    odds (2 * β) - odds β - odds (5 / 4 * β) := by
  have hr := ((fermi_rank_invariance (N := 4) (by decide) fourPlayerAdvantage
    (μ := 1) one_pos le_rfl).1 gaussianImitation prob_pos β).2.1
  rw [fourPlayerLogOdds, hr, show Finset.Ico 1 4 = {1, 2, 3} by decide]
  simp [advantages.1, advantages.2.1, advantages.2.2, odds, log_div (prob_pos _).ne'
    (prob_pos _).ne', mul_comm β]
  ring

private lemma odds_scale_slope (a : ℝ) :
    HasDerivAt (fun β => odds (a * β)) (4 / √π * a) 0 := by
  simpa [Function.comp_def] using odds_slope.comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_mul a) (by simp)

private lemma odds_scale_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β => odds (a * β) / β ^ 2) atTop (𝓝 (a ^ 2)) := by
  have ht := (odds_top.comp (tendsto_id.const_mul_atTop ha)).mul_const (a ^ 2)
  apply (show Tendsto _ _ (𝓝 (a ^ 2)) by simpa using ht).congr
  intro β
  change odds (a * β) / (a * β) ^ 2 * a ^ 2 = _
  rw [mul_pow, ← div_div, div_right_comm, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]

/-- **Rank reversal for error-function imitation.** In the four-player game with interior
advantages $(2,-1,-5/4)$, the log fixation odds $L(\beta)=\log(\rho_{12}/\rho_{21})$ are
negative for all sufficiently small positive $\beta$ and positive for all sufficiently large
$\beta$. More precisely $L'(0)=-1/\sqrt\pi$ and $L(\beta)/\beta^2\to 23/16$.
The game uses $f(x)=(1+\operatorname{erf} x)/2$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Figure 2; Supplement, §3)][wuEtAl2013weak] (not read; unverified).
The four-player witness and coefficients are derived here. -/
theorem gaussian_rank_reversal : HasDerivAt fourPlayerLogOdds (-1 / √π) 0 ∧
    Tendsto (fun β => fourPlayerLogOdds β / β ^ 2) atTop (𝓝 (23 / 16)) ∧
    (∀ᶠ β in 𝓝[>] 0, fourPlayerLogOdds β < 0) ∧ (∀ᶠ β in atTop, 0 < fourPlayerLogOdds β) := by
  have hd : HasDerivAt fourPlayerLogOdds (-1 / √π) 0 := by
    convert ((odds_scale_slope 2).sub odds_slope).sub (odds_scale_slope (5 / 4)) using 1
    · exact funext logOdds_formula
    · ring
  have ht : Tendsto (fun β => fourPlayerLogOdds β / β ^ 2) atTop (𝓝 (23 / 16)) := by
    convert ((odds_scale_top (a := 2) (by norm_num)).sub odds_top).sub
      (odds_scale_top (a := 5 / 4) (by norm_num)) using 1
    · exact funext fun β => by simp only [logOdds_formula, sub_div]
    · norm_num
  refine ⟨hd, ht, ?_, ?_⟩
  · have hs := hd.tendsto_slope_zero_right.eventually_lt_const
      (show -1 / √π < 0 by exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
    filter_upwards [hs, self_mem_nhdsWithin] with β hβ (hpos : 0 < β)
    have hmul : β⁻¹ * fourPlayerLogOdds β < 0 := by
      simpa [smul_eq_mul, logOdds_formula 0, odds] using hβ
    exact neg_of_mul_neg_right hmul (inv_pos.mpr hpos).le
  · filter_upwards [ht.eventually_const_lt (show (0 : ℝ) < 23 / 16 by norm_num),
      eventually_gt_atTop 0]
      with β hβ (hpos : 0 < β)
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hpos)).mp hβ

/-- **Gaussian imitation odds are not exponential.** No $c\in\mathbb R$ satisfies
$f(x)/f(-x)=e^{cx}$ for every real $x$, where $f(x)=(1+\operatorname{erf}x)/2$.
Indeed the log odds divided by $x^2$ tend to one rather than zero.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Supplement, §3)][wuEtAl2013weak] (not read; unverified). -/
theorem gaussian_odds_not_exponential :
    ¬ ∃ c : ℝ, ∀ x, gaussianImitation x / gaussianImitation (-x) = exp (c * x) := by
  rintro ⟨c, hc⟩
  have hlinear (x : ℝ) : odds x = c * x := by
    rw [odds, ← log_div (prob_pos _).ne' (prob_pos _).ne', hc, log_exp]
  have hzero : Tendsto (fun x => odds x / x ^ 2) atTop (𝓝 0) := by
    apply (show Tendsto (fun x : ℝ => c * x⁻¹) atTop (𝓝 0) by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hlinear]
    field_simp [hx.ne']
  exact one_ne_zero (tendsto_nhds_unique odds_top hzero)

-- The defining equations display the same formulas in generated documentation.
attribute [inherit_doc gaussianImitation] gaussianImitation.eq_1
attribute [inherit_doc fourPlayerAdvantage] fourPlayerAdvantage.eq_1
attribute [inherit_doc fourPlayerLogOdds] fourPlayerLogOdds.eq_1

end Domains.Biology.PopulationDynamics.GaussianImitation

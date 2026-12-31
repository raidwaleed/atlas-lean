/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SampleComplexityOfExploration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration of outcomes at rounds selected by the history and the action

A learning algorithm acts forever in a finite Markov decision process with reward distributions.
At each time $i$ a rule decides from the history up to time $i$ and the action $a_i$ whether the
round is selected. How far can the outcomes of the selected rounds, a reward and a next state, drift
from their means, when at most $u$ rounds are ever selected? The tail bounds of $u$ independent
draws still hold: Hoeffding's lemma applies at each selected round, given the past and the action.

**Setting.** $M$ is a finite Markov decision process with reward distributions, finitely many
states, a countable set of actions whose σ-algebras make singletons measurable, $\rho$ a learning
algorithm, viewed as a non-stationary randomized policy on histories, and $s_0$ a start state.
For every time $i$, $L_i$ is a measurable set of pairs of a history up to time $i$ and an action:
the round $i$ is selected when $(h_i, a_i) \in L_i$. The function $f$ of a reward and a next state
is measurable with values in $[0, 1]$ almost surely under the outcome law of every pair, and
$\bar f(s, a)$ is its mean under the outcome law of $(s, a)$.

* `RewardMDP.selectedDeviation`, `RewardMDP.selectedCount`: the sum
  $D_n = \sum_{i < n} \mathbf 1_{L_i}(h_i, a_i) (f(r_i, s_{i+1}) - \bar f(s_i, a_i))$ and the number
  $C_n$ of selected rounds before time $n$.
* `RewardMDP.lintegral_exp_selectedDeviation_le_one`: for every real $\lambda$ and time $n$,
  $\mathbb E[e^{\lambda D_n - \lambda^2 C_n / 8}] \le 1$.
* `RewardMDP.runMeasure_le_selectedDeviation_le`,
  `RewardMDP.runMeasure_selectedDeviation_le_neg_le`: if $C_n \le u$ on every run for a real
  $u > 0$, then for every $a \ge 0$,
  $\Pr(D_n \ge a) \le e^{-2 a^2 / u}$ and $\Pr(D_n \le -a) \le e^{-2 a^2 / u}$.

**Reading.** Only the selected rounds count, and the selection may use the action of the round:
for instance, the first $m$ visits of a state-action pair, where at most $m$ rounds are selected.
The bounds are those of Hoeffding's inequality for $u$ independent variables in $[0, 1]$. Nothing
is claimed about rounds whose selection depends on their outcome.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30.
* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Mathematical Journal 19
  (1967), 357–367.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace RewardMDP

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

/-- **The number of selected rounds before time $n$: for sets $L_i$ of pairs of a history up to time
$i$ and an action, a time $n$ and a run $\omega = (s_0, a_0, r_0, s_1, \dots)$ with histories $h_i$
up to time $i$, $C_n(\omega) = \#\{i < n : (h_i, a_i) \in L_i\}$, which is $0$ for $n = 0$.**

Source: introduced here as notation. -/
noncomputable def selectedCount (L : ∀ i : ℕ, Set ((Π j : Iic i, RunPoint S A (j : ℕ)) × A))
    (n : ℕ) (ω : Π k, RunPoint S A k) : ℝ :=
  ∑ i ∈ range n, (L i).indicator (fun _ => (1 : ℝ)) (frestrictLe i ω, (ω (i + 1)).1)

/-- **The deviation of the outcomes at the selected rounds before time $n$: for a finite set of
states and a countable set of actions, both with σ-algebras in which singletons are measurable, a
finite Markov decision process $M$ with reward distributions, sets $L_i$ of pairs of a history up to
time $i$ and an action, a real function $f$ of a reward and a next state, a time $n$ and a run
$\omega = (s_0, a_0, r_0, s_1, \dots)$ with histories $h_i$ up to time $i$,
$$D_n(\omega) = \sum_{\substack{i < n \\ (h_i, a_i) \in L_i}}
\bigl(f(r_i, s_{i+1}) - \bar f(s_i, a_i)\bigr),$$
where $\bar f(s, a)$ is the integral of $f$ under the joint law of the reward and the next state
after the action $a$ in the state $s$, read as $0$ when $f$ is not integrable there.**

Source: introduced here as notation. -/
noncomputable def selectedDeviation (M : RewardMDP S A)
    (L : ∀ i : ℕ, Set ((Π j : Iic i, RunPoint S A (j : ℕ)) × A)) (f : ℝ × S → ℝ) (n : ℕ)
    (ω : Π k, RunPoint S A k) : ℝ :=
  ∑ i ∈ range n, (L i).indicator (fun x => f (ω (i + 1)).2 -
    ∫ o, f o ∂(M.outcomeKernel (RunPoint.lastState i x.1, x.2))) (frestrictLe i ω, (ω (i + 1)).1)


section Concentration

variable (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
  (L : ∀ i : ℕ, Set ((Π j : Iic i, RunPoint S A (j : ℕ)) × A)) (f : ℝ × S → ℝ)

-- The term of round `i` in the exponent, from the history up to time `i` and the next point.
private noncomputable def stepTerm (l : ℝ) (i : ℕ)
    (x : (Π j : Iic i, RunPoint S A (j : ℕ)) × RunPoint S A (i + 1)) : ℝ :=
  (L i).indicator (fun z => l * (f x.2.2 - ∫ o, f o ∂(M.outcomeKernel
    (RunPoint.lastState i z.1, z.2))) - l ^ 2 / 8) (x.1, x.2.1)

-- The exponent read from a history up to time `n`.
private noncomputable def histExponent (l : ℝ) (n : ℕ) (h : Π j : Iic n, RunPoint S A (j : ℕ)) :
    ℝ :=
  ∑ i : Fin n, stepTerm M L f l i (frestrictLe₂ i.2.le h, h ⟨i + 1, mem_Iic.2 i.2⟩)

variable {M L f}

-- The mean of `f` under the outcome law is a measurable function of the state and the action.
private theorem measurable_outcomeMean :
    Measurable fun p : S × A => ∫ o, f o ∂(M.outcomeKernel p) :=
  measurable_of_countable _

private theorem measurable_stepTerm (hL : ∀ i, MeasurableSet (L i))
    (hf : Measurable f) (l : ℝ) (i : ℕ) : Measurable (stepTerm M L f l i) := by
  classical
  have hpair : Measurable fun x : (Π j : Iic i, RunPoint S A (j : ℕ)) × RunPoint S A (i + 1) =>
      (x.1, x.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hval : Measurable fun x : (Π j : Iic i, RunPoint S A (j : ℕ)) × RunPoint S A (i + 1) =>
      ((fun z : (Π j : Iic i, RunPoint S A (j : ℕ)) × A => l * (f x.2.2 - ∫ o, f o ∂(M.outcomeKernel
        (RunPoint.lastState i z.1, z.2))) - l ^ 2 / 8) (x.1, x.2.1)) := by
    refine ((measurable_const.mul ((hf.comp (measurable_snd.comp measurable_snd)).sub
      (measurable_outcomeMean.comp ?_))).sub measurable_const)
    exact ((RunPoint.measurable_lastState i).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)
  have : stepTerm M L f l i = fun x => if (x.1, x.2.1) ∈ L i then
      l * (f x.2.2 - ∫ o, f o ∂(M.outcomeKernel (RunPoint.lastState i x.1, x.2.1))) - l ^ 2 / 8
      else 0 := by
    funext x
    by_cases hx : (x.1, x.2.1) ∈ L i <;> simp [stepTerm, hx]
  rw [this]
  exact Measurable.ite (hpair (hL i)) hval measurable_const

private theorem measurable_histExponent (hL : ∀ i, MeasurableSet (L i))
    (hf : Measurable f) (l : ℝ) (n : ℕ) : Measurable (histExponent M L f l n) :=
  Finset.measurable_sum _ fun i _ => (measurable_stepTerm hL hf l i).comp
    ((measurable_frestrictLe₂ _).prodMk (measurable_pi_apply _))

-- The exponent of a run up to time `n` is that of its history.
private theorem histExponent_frestrictLe (l : ℝ) (n : ℕ) (ω : Π k, RunPoint S A k) :
    histExponent M L f l n (frestrictLe n ω) =
      ∑ i ∈ range n, stepTerm M L f l i (frestrictLe i ω, ω (i + 1)) := by
  rw [histExponent, ← Fin.sum_univ_eq_sum_range (fun i => stepTerm M L f l i
    (frestrictLe i ω, ω (i + 1))) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2

-- The exponent is `l D_n - l² C_n / 8`.
private theorem sum_stepTerm (l : ℝ) (n : ℕ) (ω : Π k, RunPoint S A k) :
    ∑ i ∈ range n, stepTerm M L f l i (frestrictLe i ω, ω (i + 1)) =
      l * selectedDeviation M L f n ω - l ^ 2 / 8 * selectedCount L n ω := by
  simp only [selectedDeviation, selectedCount, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : (frestrictLe i ω, (ω (i + 1)).1) ∈ L i <;> simp [stepTerm, hx]

-- Hoeffding's lemma in exponential form, from Mathlib's `hasSubgaussianMGF_of_mem_Icc`.
omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
private theorem lintegral_exp_sub_le_one {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {g : Ω → ℝ} (hg : Measurable g) (hg01 : ∀ᵐ x ∂ν, g x ∈ Set.Icc 0 1)
    (l : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * (g x - ∫ y, g y ∂ν) - l ^ 2 / 8)) ∂ν ≤ 1 := by
  have h := hasSubgaussianMGF_of_mem_Icc hg.aemeasurable hg01
  have hmgf := h.mgf_le l
  have hint := h.integrable_exp_mul l
  have e : (fun x => Real.exp (l * (g x - ∫ y, g y ∂ν) - l ^ 2 / 8)) =
      fun x => Real.exp (l * (g x - ∫ y, g y ∂ν)) * Real.exp (-(l ^ 2 / 8)) := by
    funext x
    rw [← Real.exp_add]
    ring_nf
  rw [lintegral_congr fun x => congrArg ENNReal.ofReal (congrFun e x),
    ← ofReal_integral_eq_lintegral_ofReal (hint.mul_const _)
    (ae_of_all _ fun x => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le), integral_mul_const,
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : ℝ) := by
    rw [sub_zero, nnNorm_one]
    norm_num
  rw [mgf, hc] at hmgf
  calc (∫ x, Real.exp (l * (g x - ∫ y, g y ∂ν)) ∂ν) * Real.exp (-(l ^ 2 / 8))
      ≤ Real.exp (1 / 4 * l ^ 2 / 2) * Real.exp (-(l ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

-- After a history, the exponential of the term of the next round has mean at most `1`.
private theorem lintegral_exp_stepTerm_le_one (hL : ∀ i, MeasurableSet (L i))
    (hf : Measurable f) (hf01 : ∀ p, ∀ᵐ o ∂M.outcomeKernel p, f o ∈ Set.Icc 0 1) (l : ℝ) (n : ℕ)
    (h : Π j : Iic n, RunPoint S A (j : ℕ)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (stepTerm M L f l n (h, y))) ∂M.stepKernel ρ n h ≤ 1 := by
  have hmeas : Measurable fun y : A × (ℝ × S) =>
      ENNReal.ofReal (Real.exp (stepTerm M L f l n (h, y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_stepTerm hL hf l n).comp measurable_prodMk_left))
  rw [stepKernel_def, Kernel.lintegral_compProd _ _ _ hmeas]
  calc _ ≤ ∫⁻ _, 1 ∂ρ.actionKernel n h := lintegral_mono fun a => ?_
    _ = 1 := by simp
  rw [Kernel.comap_apply]
  by_cases ha : (h, a) ∈ L n
  · simp only [stepTerm, Set.indicator_of_mem ha]
    exact lintegral_exp_sub_le_one _ hf (hf01 _) l
  · simp [stepTerm, Set.indicator_of_notMem ha]


-- The exponential of the exponent is a measurable function of the run.
private theorem measurable_exp_exponent (hL : ∀ i, MeasurableSet (L i)) (hf : Measurable f)
    (l : ℝ) (n : ℕ) : Measurable fun ω : Π k, RunPoint S A k =>
      ENNReal.ofReal (Real.exp (l * selectedDeviation M L f n ω -
        l ^ 2 / 8 * selectedCount L n ω)) := by
  have e : (fun ω : Π k, RunPoint S A k => ENNReal.ofReal (Real.exp (l *
      selectedDeviation M L f n ω - l ^ 2 / 8 * selectedCount L n ω))) =
      fun ω => ENNReal.ofReal (Real.exp (histExponent M L f l n (frestrictLe n ω))) := by
    funext ω
    rw [histExponent_frestrictLe, sum_stepTerm]
  rw [e]
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_histExponent hL hf l n).comp (measurable_frestrictLe n)))

/-- **Exponential moment of the deviation at selected rounds: let $M$ be a finite Markov decision
process with reward distributions, on a finite set of states and a countable set of actions whose
σ-algebras make singletons measurable, $\rho$ a learning algorithm, viewed as a non-stationary
randomized policy, $s_0$ a state, $L_i$ for every time $i$ a measurable set of pairs of a history up
to time $i$ and an action, and $f$ a measurable real function of a reward and a next state with
values in $[0, 1]$ almost surely under the joint law of the reward and the next state after every
action in every state. Let $D_n$ be the sum, over the times $i < n$ with $(h_i, a_i) \in L_i$, of
$f(r_i, s_{i+1}) - \bar f(s_i, a_i)$, where $\bar f(s, a)$ is the mean of $f$ under that law, and
$C_n$ the number of these times. Then for every real $\lambda$ and every $n$, under the law of the
run of the algorithm in $M$ from $s_0$,
$$\mathbb E\bigl[e^{\lambda D_n - \lambda^2 C_n / 8}\bigr] \le 1.$$**

Source: in substance, Hoeffding's lemma (W. Hoeffding, *Probability inequalities for sums of
bounded random variables*, Journal of the American Statistical Association 58 (1963), 13–30)
applied round after round, as in the Hoeffding–Azuma inequality (K. Azuma, *Weighted sums of
certain dependent random variables*, Tohoku Mathematical Journal 19 (1967), 357–367). Derived
here: the form for rounds selected by the history and the action in a run of a Markov decision
process. -/
theorem lintegral_exp_selectedDeviation_le_one (hL : ∀ i, MeasurableSet (L i))
    (hf : Measurable f) (hf01 : ∀ p, ∀ᵐ o ∂M.outcomeKernel p, f o ∈ Set.Icc 0 1) (l : ℝ)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * selectedDeviation M L f n ω -
      l ^ 2 / 8 * selectedCount L n ω)) ∂M.runMeasure ρ s₀ ≤ 1 := by
  simp_rw [← sum_stepTerm]
  induction n with
  | zero => simp
  | succ n ih =>
    have hF : Measurable fun x : (Π j : Iic n, RunPoint S A (j : ℕ)) × RunPoint S A (n + 1) =>
        ENNReal.ofReal (Real.exp (histExponent M L f l n x.1 + stepTerm M L f l n x)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_histExponent hL hf l n).comp measurable_fst).add
          (measurable_stepTerm hL hf l n)))
    have hpair : Measurable fun ω : Π k, RunPoint S A k => (frestrictLe n ω, ω (n + 1)) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have hH : Measurable fun h : Π j : Iic n, RunPoint S A (j : ℕ) =>
        ENNReal.ofReal (Real.exp (histExponent M L f l n h)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_histExponent hL hf l n))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ range (n + 1),
          stepTerm M L f l i (frestrictLe i ω, ω (i + 1)))) ∂M.runMeasure ρ s₀
        = ∫⁻ ω, (fun x : (Π j : Iic n, RunPoint S A (j : ℕ)) × RunPoint S A (n + 1) =>
            ENNReal.ofReal (Real.exp (histExponent M L f l n x.1 + stepTerm M L f l n x)))
            (frestrictLe n ω, ω (n + 1)) ∂M.runMeasure ρ s₀ := by
          refine lintegral_congr fun ω => ?_
          rw [sum_range_succ, ← histExponent_frestrictLe]
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (histExponent M L f l n x.1 + stepTerm M L f l n x))
            ∂((M.runMeasure ρ s₀).map (frestrictLe n) ⊗ₘ M.stepKernel ρ n) := by
          rw [← lintegral_map hF hpair, runMeasure_def,
            Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      _ = ∫⁻ h, ENNReal.ofReal (Real.exp (histExponent M L f l n h)) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (stepTerm M L f l n (h, y))) ∂M.stepKernel ρ n h
            ∂(M.runMeasure ρ s₀).map (frestrictLe n) := by
          rw [Measure.lintegral_compProd hF]
          refine lintegral_congr fun h => ?_
          have hY : Measurable fun y : RunPoint S A (n + 1) =>
              ENNReal.ofReal (Real.exp (stepTerm M L f l n (h, y))) :=
            ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              ((measurable_stepTerm hL hf l n).comp measurable_prodMk_left))
          rw [← lintegral_const_mul _ hY]
          refine lintegral_congr fun y => ?_
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ∫⁻ h, ENNReal.ofReal (Real.exp (histExponent M L f l n h))
            ∂(M.runMeasure ρ s₀).map (frestrictLe n) := by
          refine lintegral_mono fun h => ?_
          calc _ ≤ ENNReal.ofReal (Real.exp (histExponent M L f l n h)) * 1 :=
                mul_le_mul' le_rfl (lintegral_exp_stepTerm_le_one ρ hL hf hf01 l n h)
            _ = _ := mul_one _
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ range n,
            stepTerm M L f l i (frestrictLe i ω, ω (i + 1)))) ∂M.runMeasure ρ s₀ := by
          rw [lintegral_map hH (measurable_frestrictLe n)]
          simp_rw [histExponent_frestrictLe]
      _ ≤ 1 := ih

/-- **Upper tail of the deviation at selected rounds: let $M$ be a finite Markov decision process
with reward distributions, on a finite set of states and a countable set of actions whose σ-algebras
make singletons measurable, $\rho$ a learning algorithm, viewed as a non-stationary randomized
policy, $s_0$ a state, $L_i$ for every time $i$ a measurable set of pairs of a history up to time
$i$ and an action, and $f$ a measurable real function of a reward and a next state with values in
$[0, 1]$ almost surely under the joint law of the reward and the next state after every action in
every state. Let $D_n$ be the sum, over the times $i < n$ with $(h_i, a_i) \in L_i$, of
$f(r_i, s_{i+1}) - \bar f(s_i, a_i)$, where $\bar f(s, a)$ is the mean of $f$ under that law, and
$C_n$ the number of these times. If $u > 0$ and $C_n \le u$ on every run, then for every $a \ge 0$
the runs of the algorithm in $M$ from $s_0$ with $D_n \ge a$ have probability at most
$e^{-2 a^2 / u}$.**

Source: in substance, the Hoeffding–Azuma inequality (K. Azuma, *Weighted sums of certain dependent
random variables*, Tohoku Mathematical Journal 19 (1967), 357–367), with Hoeffding's lemma (W.
Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the American
Statistical Association 58 (1963), 13–30). Derived here: the form for rounds selected by the history
and the action in a run of a Markov decision process. -/
theorem runMeasure_le_selectedDeviation_le (hL : ∀ i, MeasurableSet (L i)) (hf : Measurable f)
    (hf01 : ∀ p, ∀ᵐ o ∂M.outcomeKernel p, f o ∈ Set.Icc 0 1) {n : ℕ} {u : ℝ} (hu : 0 < u)
    (hC : ∀ ω, selectedCount L n ω ≤ u) {a : ℝ} (ha : 0 ≤ a) :
    M.runMeasure ρ s₀ {ω | a ≤ selectedDeviation M L f n ω} ≤
      ENNReal.ofReal (Real.exp (-2 * a ^ 2 / u)) := by
  set l := 4 * a / u with hl_def
  have hl : 0 ≤ l := by positivity
  set c := ENNReal.ofReal (Real.exp (l * a - l ^ 2 / 8 * u)) with hc_def
  have hsub : {ω | a ≤ selectedDeviation M L f n ω} ⊆ {ω | c ≤ ENNReal.ofReal (Real.exp
      (l * selectedDeviation M L f n ω - l ^ 2 / 8 * selectedCount L n ω))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : l * a ≤ l * selectedDeviation M L f n ω := mul_le_mul_of_nonneg_left hω hl
    have h2 : l ^ 2 / 8 * selectedCount L n ω ≤ l ^ 2 / 8 * u :=
      mul_le_mul_of_nonneg_left (hC ω) (by positivity)
    linarith
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := M.runMeasure ρ s₀)
    (measurable_exp_exponent (M := M) hL hf l n).aemeasurable c
  have hle := hmarkov.trans (lintegral_exp_selectedDeviation_le_one ρ s₀ hL hf hf01 l n)
  have hc : c = ENNReal.ofReal (Real.exp (2 * a ^ 2 / u)) := by
    rw [hc_def, hl_def]
    congr 2
    field_simp
    ring
  have hc0 : c ≠ 0 := by rw [hc]; exact ENNReal.ofReal_ne_zero_iff.2 (Real.exp_pos _)
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc M.runMeasure ρ s₀ {ω | a ≤ selectedDeviation M L f n ω}
      ≤ M.runMeasure ρ s₀ {ω | c ≤ ENNReal.ofReal (Real.exp
          (l * selectedDeviation M L f n ω - l ^ 2 / 8 * selectedCount L n ω))} :=
        measure_mono hsub
    _ ≤ c⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]
        exact hle
    _ = ENNReal.ofReal (Real.exp (-2 * a ^ 2 / u)) := by
        rw [hc, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
        congr 2
        ring

/-- **Lower tail of the deviation at selected rounds: let $M$ be a finite Markov decision process
with reward distributions, on a finite set of states and a countable set of actions whose σ-algebras
make singletons measurable, $\rho$ a learning algorithm, viewed as a non-stationary randomized
policy, $s_0$ a state, $L_i$ for every time $i$ a measurable set of pairs of a history up to time
$i$ and an action, and $f$ a measurable real function of a reward and a next state with values in
$[0, 1]$ almost surely under the joint law of the reward and the next state after every action in
every state. Let $D_n$ be the sum, over the times $i < n$ with $(h_i, a_i) \in L_i$, of
$f(r_i, s_{i+1}) - \bar f(s_i, a_i)$, where $\bar f(s, a)$ is the mean of $f$ under that law, and
$C_n$ the number of these times. If $u > 0$ and $C_n \le u$ on every run, then for every $a \ge 0$
the runs of the algorithm in $M$ from $s_0$ with $D_n \le -a$ have probability at most
$e^{-2 a^2 / u}$.**

Source: in substance, the Hoeffding–Azuma inequality (K. Azuma, *Weighted sums of certain dependent
random variables*, Tohoku Mathematical Journal 19 (1967), 357–367), with Hoeffding's lemma (W.
Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the American
Statistical Association 58 (1963), 13–30). Derived here: the form for rounds selected by the history
and the action in a run of a Markov decision process. -/
theorem runMeasure_selectedDeviation_le_neg_le (hL : ∀ i, MeasurableSet (L i))
    (hf : Measurable f) (hf01 : ∀ p, ∀ᵐ o ∂M.outcomeKernel p, f o ∈ Set.Icc 0 1) {n : ℕ} {u : ℝ}
    (hu : 0 < u) (hC : ∀ ω, selectedCount L n ω ≤ u) {a : ℝ} (ha : 0 ≤ a) :
    M.runMeasure ρ s₀ {ω | selectedDeviation M L f n ω ≤ -a} ≤
      ENNReal.ofReal (Real.exp (-2 * a ^ 2 / u)) := by
  have hneg : ∀ ω, selectedDeviation M L (fun o => 1 - f o) n ω =
      -selectedDeviation M L f n ω := by
    intro ω
    simp only [selectedDeviation, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : (frestrictLe i ω, (ω (i + 1)).1) ∈ L i
    · simp only [Set.indicator_of_mem hx]
      set ν := M.outcomeKernel (RunPoint.lastState i (frestrictLe i ω), (ω (i + 1)).1)
      have hint : Integrable f ν := Integrable.of_mem_Icc 0 1 hf.aemeasurable (hf01 _)
      rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul]
      ring
    · simp [Set.indicator_of_notMem hx]
  have h := runMeasure_le_selectedDeviation_le ρ s₀ hL (f := fun o => 1 - f o)
    (measurable_const.sub hf) (fun p => (hf01 p).mono fun o ho => ⟨by linarith [ho.2],
      by linarith [ho.1]⟩) hu hC ha
  refine le_trans (measure_mono fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq, hneg] at hω ⊢
  linarith

end Concentration

end RewardMDP

end Cslib.Algorithms.Lean.MarkovDecision

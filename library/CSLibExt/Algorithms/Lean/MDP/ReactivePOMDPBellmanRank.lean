/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanRankExamples
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import MathlibExt.Probability.FiniteProbability
import CSLibExt.Crypto.Framework.LazySampling
import Mathlib.Tactic

/-!
# Bellman rank of tabular, low-rank and reactive processes, level by level

A contextual decision process with horizon $H$ on contexts $\mathcal X$ and actions $\mathcal A$,
with a class $\mathcal F$ of value functions, each with a policy $\pi_f$, has Bellman rank at most
$k$ with norm parameter $\zeta$ when its average Bellman errors factor as
$\mathcal E(f, \pi_{f'}, h) = \langle \nu_h(f'), \xi_h(f) \rangle$ with $k$ coordinates and
$\lVert \nu_h(f') \rVert_2 \lVert \xi_h(f) \rVert_2 \le \zeta$. Three processes built from a
Markov decision process have a small one: the episodic process with finitely many states, read
level by level; the same with transition laws of low rank; and the reactive process, whose state
is hidden and shows an observation drawn from a law of the state.

* `bellmanRank_le_card_of_bind`: for any set of contexts, if at every step the law of the context
  under every roll-in policy of the class is a mixture of laws fixed by the step, indexed by a
  finite type $L$, and the class is bounded by $C$, the Bellman rank with norm parameter
  $\zeta \ge (2C+1)\sqrt{|L|}$ is at most $|L|$.
* `reactiveProcess`, `reactiveStateLaw`, `contextLaw_reactiveProcess`: the process of a Markov
  decision process with finitely many states whose state is hidden and shows an observation drawn
  from a law $Z_s$ of the state, with contexts the triples of a level, a hidden state and an
  observation; the law of its context is the mixture, over the hidden states, of the observation
  laws, weighted by the law of the hidden state.
* `bellmanRank_reactiveProcess_le_card`: its Bellman rank with $\zeta \ge (2C+1)\sqrt{|\mathcal S|}$
  is at most the number of hidden states, for observations of any kind.
* `episodicProcess`: the process of an episodic Markov decision process with finitely many states,
  transition laws and rewards that may depend on the step, with contexts the pairs of a level and
  a state.
* `bellmanRank_episodicProcess_le_card`: its Bellman rank with
  $\zeta \ge (2C+1)\sqrt{|\mathcal S|}$ is at most the number of states.
* `bellmanRank_episodicProcess_le_of_lowRank`: if its transition laws factor at every step through
  $d \ge 1$ coordinates, $P_h(s' \mid s, a) = \langle \varphi_h(s, a), \mu_h(s') \rangle$, with
  $\lVert \varphi_h(s, a) \rVert_2 \le B$ and $\sum_{s'} \lVert \mu_h(s') \rVert_2 \le B'$, its
  Bellman rank with $\zeta \ge \max(2C+1, BB'(2C+1))$ is at most $d$.

**Reading.** In each case the average Bellman error is the mean of a quantity of the evaluated
function over a quantity of the roll-in policy — the law of the state of the level, the initial law
at step $0$ or the mean feature vector of the step before at later steps, or the law of the hidden
state — which is a factorization with as many coordinates as that quantity has.

## Conventions

Steps are numbered from $0$: step $h$ here is level $h+1$ in the numbering $1, \dots, H$ of the
source. The level of a context stops at $H$, the last level, so that the contexts of a run of $H$
steps carry their step. The features $\varphi_h$ and $\mu_h$ of step $h$ govern the move from level
$h$ to level $h + 1$. Each bound names the norm parameter for which it holds, since the Bellman
rank is defined with one. A reactive learner reads only the level and the observation; its value
functions and policies are those of the class that do not read the hidden state.

## References

* [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
  Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual],
  arXiv:1610.09512v2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset MeasureTheory

namespace ContextualDecisionProcess

variable {X A : Type*} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]
  [MeasurableSingletonClass X]

-- Every bounded real function is integrable for the law of a probability mass function, however
-- large the space of contexts: the law lives on its countable support.
private theorem integrable_toMeasure_of_abs_le (p : PMF X) {g : X → ℝ} {C : ℝ}
    (hg : ∀ x, |g x| ≤ C) : Integrable g p.toMeasure := by
  have hc : p.support.Countable := p.support_countable
  have hmeas : Measurable (p.support.indicator g) :=
    (measurable_const : Measurable fun _ : X ↦ (0 : ℝ)).measurable_of_countable_ne
      (hc.mono fun x hx ↦ by
        by_contra h
        exact hx (by simp [Set.indicator_of_notMem h]))
  have hae : p.support.indicator g =ᵐ[p.toMeasure] g := by
    rw [← p.restrict_toMeasure_support]
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    simp [Set.indicator, hx]
  exact Integrable.of_bound (hmeas.aestronglyMeasurable.congr hae) C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg x)

omit [MeasurableSingletonClass X] in
-- The Bellman error at a context is bounded when the value function is, for every set of
-- contexts: the reward lies in `[0, 1]` and the next term is bounded by `C`.
private theorem abs_contextBellmanError_le_of_abs_le (M : ContextualDecisionProcess X A level)
    {f : X → A → ℝ} {C : ℝ} (hf : ∀ x a, |f x a| ≤ C) (π : X → A) (h : ℕ) (x : X) :
    |M.contextBellmanError f π h x| ≤ 2 * C + 1 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf x (π x))
  have hrew : ∀ᵐ z ∂M.stepLaw x (π x), z.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (M.ae_reward_mem_Icc x (π x))
  have hbound : ∀ᵐ z ∂M.stepLaw x (π x),
      ‖z.1 + (if h + 1 < H then f z.2 (π z.2) else 0)‖ ≤ C + 1 := by
    filter_upwards [hrew] with z hz
    have hV : |(if h + 1 < H then f z.2 (π z.2) else 0)| ≤ C := by
      split_ifs
      · exact hf _ _
      · simpa using hC
    rw [Real.norm_eq_abs]
    calc |z.1 + (if h + 1 < H then f z.2 (π z.2) else 0)|
        ≤ |z.1| + |(if h + 1 < H then f z.2 (π z.2) else 0)| := abs_add_le _ _
      _ ≤ 1 + C := by
          refine add_le_add ?_ hV
          rw [abs_of_nonneg hz.1]
          exact hz.2
      _ = C + 1 := by ring
  have hint := norm_integral_le_of_norm_le_const hbound
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hint
  rw [contextBellmanError]
  calc |f x (π x) - ∫ z, (z.1 + if h + 1 < H then f z.2 (π z.2) else 0) ∂M.stepLaw x (π x)|
      ≤ |f x (π x)| + |∫ z, (z.1 + if h + 1 < H then f z.2 (π z.2) else 0) ∂M.stepLaw x (π x)| :=
        abs_sub _ _
    _ ≤ C + (C + 1) := add_le_add (hf _ _) hint
    _ = 2 * C + 1 := by ring

/-- **For a contextual decision process with horizon $H$ on contexts $\mathcal X$ of any kind,
whose singletons are measurable, a class $\mathcal F$ of value functions, each with a policy
$\pi_f$ and with $|f(x, a)| \le C$ for all contexts $x$ and actions $a$, a finite type $L$ and laws
$Z_{h,l}$ of the context indexed by a step $h$ and $l \in L$ that do not depend on the policy: if
for every step $h < H$ and every $f' \in \mathcal F$ the law of the context after $h$ steps under
$\pi_{f'}$ is a mixture of the $Z_{h,l}$ with weights given by a law $w_{f'}(h, \cdot)$ on $L$, then
for every $\zeta \ge (2C+1)\sqrt{|L|}$ the Bellman rank with norm parameter $\zeta$ is at most the
cardinality of $L$.** In symbols, the hypothesis is

$$
\mathbb P^{\pi_{f'}}(x_h \in \cdot) = \sum_{l \in L} w_{f'}(h, l)\, Z_{h,l} ,
$$

and the factorization takes $\nu_h(f') = (w_{f'}(h, l))_l$ and
$\xi_h(f) = \big(\int \mathcal E_x(f, \pi_f, h) \, \mathrm d Z_{h,l}(x)\big)_l$, with
$\mathcal E_x(f, \pi_f, h)$ the Bellman error of $f$ at the context $x$. No finiteness of the
contexts is needed: a bounded function is integrable for a law of finite or countable support.

Source: derived here, for the processes of
[N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual]. -/
theorem bellmanRank_le_card_of_bind {L : Type*} [Fintype L]
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A)
    (𝓕 : Set (X → A → ℝ)) {C ζ : ℝ} (W : (X → A → ℝ) → ℕ → PMF L) (Z : ℕ → L → PMF X)
    (hmix : ∀ h < H, ∀ f' ∈ 𝓕, M.contextLaw (pol f') h = (W f' h).bind (Z h))
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : (2 * C + 1) * Real.sqrt (Fintype.card L) ≤ ζ) :
    M.bellmanRank pol 𝓕 ζ ≤ Fintype.card L := by
  classical
  set e : (X → A → ℝ) → ℕ → L → ℝ := fun f h l ↦
    ∫ x, M.contextBellmanError f (pol f) h x ∂(Z h l).toMeasure with he
  have hcbe : ∀ f ∈ 𝓕, ∀ h x, |M.contextBellmanError f (pol f) h x| ≤ 2 * C + 1 :=
    fun f hf h x ↦ abs_contextBellmanError_le_of_abs_le M (hC f hf) (pol f) h x
  have habs : ∀ f ∈ 𝓕, ∀ h l, |e f h l| ≤ 2 * C + 1 := fun f hf h l ↦ by
    have hn := norm_integral_le_of_norm_le_const (μ := (Z h l).toMeasure) (C := 2 * C + 1)
      (f := fun x ↦ M.contextBellmanError f (pol f) h x)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hcbe f hf h x)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at hn
  refine bellmanRank_le_card_of_sum M pol 𝓕 ζ (w := fun f' h l ↦ (W f' h l).toReal) (e := e)
    (fun h hh f' hf' f hf ↦ ?_) (fun h hh f' hf' f hf ↦ ?_)
  · have hmeasure : (M.contextLaw (pol f') h).toMeasure =
        Measure.sum fun l ↦ (W f' h l) • (Z h l).toMeasure := by
      rw [hmix h hh f' hf']
      ext s hs
      rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.sum_apply _ hs]
      rfl
    have hint : Integrable (fun x ↦ M.contextBellmanError f (pol f) h x)
        (Measure.sum fun l ↦ (W f' h l) • (Z h l).toMeasure) := by
      rw [← hmeasure]
      exact integrable_toMeasure_of_abs_le _ (hcbe f hf h)
    change ∫ x, M.contextBellmanError f (pol f) h x ∂(M.contextLaw (pol f') h).toMeasure = _
    rw [hmeasure, integral_sum_measure hint, tsum_fintype]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul]
  · obtain ⟨x₀, -⟩ := M.init.support_nonempty
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC f hf x₀ (pol f x₀))
    have hw1 : Real.sqrt (∑ l, (W f' h l).toReal ^ 2) ≤ 1 :=
      sqrt_sum_sq_le_one (fun _ ↦ ENNReal.toReal_nonneg)
        (MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _)
    have he1 : Real.sqrt (∑ l, e f h l ^ 2) ≤ (2 * C + 1) * Real.sqrt (Fintype.card L) :=
      sqrt_sum_sq_le (by linarith : 0 ≤ 2 * C + 1) (habs f hf h)
    calc Real.sqrt (∑ l, (W f' h l).toReal ^ 2) * Real.sqrt (∑ l, e f h l ^ 2)
        ≤ 1 * ((2 * C + 1) * Real.sqrt (Fintype.card L)) :=
          mul_le_mul hw1 he1 (Real.sqrt_nonneg _) zero_le_one
      _ ≤ ζ := by rw [one_mul]; exact hζ

end ContextualDecisionProcess

section Reactive

variable {S A O : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace O] [MeasurableSingletonClass O]

/-- **The reactive process of a Markov decision process whose state is hidden: for a Markov
decision process $M$ on finitely many states $\mathcal S$ and actions $\mathcal A$, with transition
probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ and rewards $r(s, a)$ in
$[0, 1]$, a law $Z_s$ of the observation for each state $s$, a law $b_0$ of the first state and a
horizon $H$, the contextual decision process whose contexts are the triples $(h, s, o)$ of a level,
a hidden state and an observation, whose first context is $(0, s, o)$ with $s$ drawn from $b_0$ and
$o$ from $Z_s$, and which after action $a$ in the context $(h, s, o)$ pays the reward $r(s, a)$ and
moves to the context $(\min(h + 1, H), s', o')$ with $s'$ drawn from $P(\cdot \mid s, a)$ and $o'$
from $Z_{s'}$.** The state of $M$ is hidden and shows an observation drawn from the law $Z_s$ of the
state. A value function and a policy of the class read the context; those of a reactive learner
read only the level and the observation, $f(h, s, o, a) = g(h, o, a)$ and $\pi(h, s, o) = q(h, o)$.

Source: introduced here as notation, for the reactive partially observable processes of
[N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual]. -/
noncomputable def reactiveProcess (M : MDP S A ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (Z : S → PMF O) (b₀ : PMF S) (H : ℕ) :
    ContextualDecisionProcess (Fin (H + 1) × S × O) A (fun x ↦ x.1) where
  init := b₀.bind fun s ↦ (Z s).map fun o ↦ (0, s, o)
  trans x a := (PMF.ofFintype (fun s' ↦ ENNReal.ofReal (M.prob x.2.1 a s'))
      (by rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ hM.1 x.2.1 a s', hM.2 x.2.1 a,
        ENNReal.ofReal_one])).bind fun s' ↦
    (Z s').map fun o' ↦ (Fin.clamp (x.1 + 1) H, s', o')
  reward x a := Measure.dirac (M.reward x.2.1 a)
  isProbabilityMeasure_reward _ _ := by infer_instance
  ae_reward_mem_Icc x a := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (hr x.2.1 a)
  level_eq_zero_of_mem_support_init x hx := by
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨s, -, hs⟩ := hx
    rw [PMF.mem_support_map_iff] at hs
    obtain ⟨o, -, rfl⟩ := hs
    rfl
  level_eq_succ_of_mem_support_trans x a x' hx hx' := by
    rw [PMF.mem_support_bind_iff] at hx'
    obtain ⟨s', -, hs'⟩ := hx'
    rw [PMF.mem_support_map_iff] at hs'
    obtain ⟨o', -, rfl⟩ := hs'
    simp only [Fin.clamp]
    omega

/-- **The law of the hidden state of the reactive process: for a Markov decision process on
finitely many states with transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum
to $1$, a law $Z_s$ of the observation for each state $s$, a law $b_0$ of the first state, a horizon
$H$ and a deterministic policy $\pi$ of the reactive process, a map from the triples of a level, a
hidden state and an observation to the actions, the law of the hidden state after $k$ steps: $b_0$
for $k = 0$, and after $k + 1$ steps the law of $s'$ drawn from
$P(\cdot \mid s, \pi(\min(k, H), s, o))$, with $s$ drawn from the law after $k$ steps and $o$ from
$Z_s$.**

Source: introduced here as notation. -/
noncomputable def reactiveStateLaw (M : MDP S A ℝ) (hM : M.Stochastic) (Z : S → PMF O)
    (b₀ : PMF S) {H : ℕ} (π : Fin (H + 1) × S × O → A) : ℕ → PMF S
  | 0 => b₀
  | k + 1 => (reactiveStateLaw M hM Z b₀ π k).bind fun s ↦ (Z s).bind fun o ↦
      PMF.ofFintype (fun s' ↦ ENNReal.ofReal (M.prob s (π (Fin.clamp k H, s, o)) s'))
        (by rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ hM.1 s _ s', hM.2 s _,
          ENNReal.ofReal_one])

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace O]
  [MeasurableSingletonClass O] in
/-- **For a Markov decision process on finitely many states with transition probabilities that
are nonnegative and sum to $1$ and rewards in $[0, 1]$, whose state is hidden and shows an
observation drawn from a law $Z_s$ of the state, a law $b_0$ of the first state, a horizon $H$, a
deterministic policy $\pi$ of its reactive process and a number $h$ of steps, the law of the
context of the reactive process after $h$ steps under $\pi$ is the mixture, over the hidden states
$s$, of the laws of $(\min(h, H), s, o)$ with $o$ drawn from $Z_s$, weighted by the law of the
hidden state after $h$ steps.** In symbols,

$$
\mathbb P^\pi(x_h \in \cdot) =
  \sum_{s} \mathbb P^\pi(s_h = s)\, (\delta_{\min(h, H)} \otimes \delta_s \otimes Z_s) .
$$

Source: derived here. -/
theorem contextLaw_reactiveProcess (M : MDP S A ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (Z : S → PMF O) (b₀ : PMF S) {H : ℕ}
    (π : Fin (H + 1) × S × O → A) (h : ℕ) :
    (reactiveProcess M hM hr Z b₀ H).contextLaw π h =
      (reactiveStateLaw M hM Z b₀ π h).bind fun s ↦
        (Z s).map fun o ↦ (Fin.clamp h H, s, o) := by
  induction h with
  | zero => rfl
  | succ k ih =>
    have hl : Fin.clamp ((Fin.clamp k H : ℕ) + 1) H = Fin.clamp (k + 1) H := by
      apply Fin.ext
      simp only [Fin.clamp]
      omega
    rw [ContextualDecisionProcess.contextLaw, ih, reactiveStateLaw]
    simp only [reactiveProcess, PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind, hl]

/-- **For a Markov decision process on a finite set $\mathcal S$ of states with transition
probabilities that are nonnegative and sum to $1$ and rewards in $[0, 1]$, whose state is hidden
and shows an observation drawn from a law $Z_s$ of the state, with observations of any kind whose
singletons are measurable, a law $b_0$ of the first state and a horizon $H$, and for every class of
value functions on the triples of a level, a hidden state and an observation, each with a policy
and with $|f(x, a)| \le C$ for all contexts $x$ and actions $a$, the Bellman rank of the reactive
process with norm parameter $\zeta \ge (2C+1)\sqrt{|\mathcal S|}$ is at most the number
$|\mathcal S|$ of hidden states.** The factorization takes the law of the hidden state after $h$
steps under the roll-in policy and the mean, over the observation drawn from $Z_s$, of the Bellman
error at $(h, s, o)$. The value functions and policies of a reactive learner, which read only the
level and the observation, are a case: the theorem holds for every class.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual], in
substance. -/
theorem bellmanRank_reactiveProcess_le_card (M : MDP S A ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (Z : S → PMF O) (b₀ : PMF S) {H : ℕ}
    (pol : ((Fin (H + 1) × S × O) → A → ℝ) → (Fin (H + 1) × S × O) → A)
    (𝓕 : Set ((Fin (H + 1) × S × O) → A → ℝ)) {C ζ : ℝ}
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : (2 * C + 1) * Real.sqrt (Fintype.card S) ≤ ζ) :
    (reactiveProcess M hM hr Z b₀ H).bellmanRank pol 𝓕 ζ ≤ Fintype.card S :=
  ContextualDecisionProcess.bellmanRank_le_card_of_bind _ pol 𝓕
    (fun f' h ↦ reactiveStateLaw M hM Z b₀ (pol f') h)
    (fun h s ↦ (Z s).map fun o ↦ (Fin.clamp h H, s, o))
    (fun h _ f' _ ↦ contextLaw_reactiveProcess M hM hr Z b₀ (pol f') h) hC hζ

end Reactive

section Level

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The episodic process of a Markov decision process, level by level: for finitely many states
$\mathcal S$, actions $\mathcal A$, transition laws $P_h(\cdot \mid s, a)$ and rewards
$r_h(s, a) \in [0, 1]$ that may depend on the step $h$, a law $b_0$ of the first state and a
horizon $H$, the contextual decision process whose contexts are the pairs $(h, s)$ of a level and
a state, whose first context is $(0, s)$ with $s$ drawn from $b_0$, and which after action $a$ in
the context $(h, s)$ pays the reward $r_h(s, a)$ and moves to the context $(\min(h + 1, H), s')$
with $s'$ drawn from $P_h(\cdot \mid s, a)$.**

Source: introduced here as notation, for the episodic processes of
[N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual]. -/
noncomputable def episodicProcess (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)
    (hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1) (b₀ : PMF S) (H : ℕ) :
    ContextualDecisionProcess (Fin (H + 1) × S) A (fun x ↦ x.1) where
  init := b₀.map fun s ↦ (0, s)
  trans x a := (P x.1 x.2 a).map fun s' ↦ (Fin.clamp (x.1 + 1) H, s')
  reward x a := Measure.dirac (r x.1 x.2 a)
  isProbabilityMeasure_reward _ _ := by infer_instance
  ae_reward_mem_Icc x a := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (hr x.1 x.2 a)
  level_eq_zero_of_mem_support_init x hx := by
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨s, -, rfl⟩ := hx
    rfl
  level_eq_succ_of_mem_support_trans x a x' hx hx' := by
    rw [PMF.mem_support_map_iff] at hx'
    obtain ⟨s', -, rfl⟩ := hx'
    simp only [Fin.clamp]
    omega

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
-- A law that gives no mass outside the fixed points of a map is its own image under that map.
private theorem pmf_map_eq_self {Y : Type*} (p : PMF Y) {g : Y → Y}
    (hg : ∀ y ∈ p.support, g y = y) : p.map g = p := by
  calc p.map g = p.map id :=
    Cslib.Crypto.Framework.LazySampling.map_congr_support p fun y hy ↦ hg y hy
    _ = p := PMF.map_id p

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- Before the last level, the context reached after `h` steps has level `h`.
private theorem contextLaw_episodicProcess_eq (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)
    (hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1) (b₀ : PMF S) {H : ℕ}
    (π : Fin (H + 1) × S → A) {h : ℕ} (hh : h ≤ H) :
    (episodicProcess P r hr b₀ H).contextLaw π h =
      ((episodicProcess P r hr b₀ H).contextLaw π h).map fun x ↦ (Fin.clamp h H, x.2) := by
  refine (pmf_map_eq_self _ fun x hx ↦ ?_).symm
  have hl := (episodicProcess P r hr b₀ H).level_eq_of_mem_support_contextLaw π hh hx
  refine Prod.ext (Fin.ext ?_) rfl
  simp only [Fin.clamp] at hl ⊢
  omega

/-- **For an episodic Markov decision process on a finite set $\mathcal S$ of states, with
transition laws and rewards in $[0, 1]$ that may depend on the step, a law $b_0$ of the first state
and a horizon $H$, and for every class of value functions on the pairs of a level and a state, each
with a policy and with $|f(x, a)| \le C$ for all contexts $x$ and actions $a$, the Bellman rank of
its episodic process with norm parameter $\zeta \ge (2C+1)\sqrt{|\mathcal S|}$ is at most the
number $|\mathcal S|$ of states.** The factorization takes the law of the state of the level
reached after $h$ steps under the roll-in policy, and the Bellman error at $(h, s)$.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual], in
substance. -/
theorem bellmanRank_episodicProcess_le_card (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)
    (hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1) (b₀ : PMF S) {H : ℕ}
    (pol : ((Fin (H + 1) × S) → A → ℝ) → (Fin (H + 1) × S) → A)
    (𝓕 : Set ((Fin (H + 1) × S) → A → ℝ)) {C ζ : ℝ}
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : (2 * C + 1) * Real.sqrt (Fintype.card S) ≤ ζ) :
    (episodicProcess P r hr b₀ H).bellmanRank pol 𝓕 ζ ≤ Fintype.card S := by
  refine ContextualDecisionProcess.bellmanRank_le_card_of_bind _ pol 𝓕
    (fun f' h ↦ ((episodicProcess P r hr b₀ H).contextLaw (pol f') h).map Prod.snd)
    (fun h s ↦ PMF.pure (Fin.clamp h H, s)) (fun h hh f' _ ↦ ?_) hC hζ
  rw [show (fun s ↦ PMF.pure (Fin.clamp h H, s)) =
      PMF.pure ∘ fun s : S ↦ (Fin.clamp h H, s) from rfl, PMF.bind_pure_comp, PMF.map_comp]
  exact contextLaw_episodicProcess_eq P r hr b₀ (pol f') hh.le

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
-- The image of a law of the state under the map to the contexts of one level gives a context the
-- mass of its state when the context is on that level, and nothing otherwise.
private theorem map_mk_apply {H : ℕ} (p : PMF S) (c : Fin (H + 1)) (x' : Fin (H + 1) × S) :
    (p.map fun s' ↦ (c, s')) x' = if x'.1 = c then p x'.2 else 0 := by
  rw [PMF.map_apply]
  by_cases hc : x'.1 = c
  · simp only [hc, ite_true]
    rw [tsum_eq_single x'.2]
    · simp [Prod.ext_iff, hc]
    · intro b hb
      simp [Prod.ext_iff, hc, Ne.symm hb]
  · simp [Prod.ext_iff, hc]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
-- With factorized transition laws, the law of the context one step later, before the last
-- level, is a factorized law on the next level.
private theorem contextLaw_succ_episodicProcess {P : ℕ → S → A → PMF S} {r : ℕ → S → A → ℝ}
    {hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1} {b₀ : PMF S} {H d : ℕ}
    {φ : ℕ → S → A → Fin d → ℝ} {μ : ℕ → S → Fin d → ℝ}
    (hlr : ∀ h s a s', (P h s a s').toReal = ∑ i, φ h s a i * μ h s' i)
    (π : Fin (H + 1) × S → A) {k : ℕ} (hk : k < H) (x' : Fin (H + 1) × S) :
    ((episodicProcess P r hr b₀ H).contextLaw π (k + 1) x').toReal =
      if x'.1 = Fin.clamp (k + 1) H then
        ∑ i, (∑ x, ((episodicProcess P r hr b₀ H).contextLaw π k x).toReal * φ k x.2 (π x) i) *
          μ k x'.2 i
      else 0 := by
  set p := (episodicProcess P r hr b₀ H).contextLaw π k with hp
  have hterm : ∀ x, (p x * (episodicProcess P r hr b₀ H).trans x (π x) x').toReal =
      if x'.1 = Fin.clamp (k + 1) H then
        (p x).toReal * ∑ i, φ k x.2 (π x) i * μ k x'.2 i else 0 := by
    intro x
    by_cases hx : p x = 0
    · simp [hx]
    · have hl := (episodicProcess P r hr b₀ H).level_eq_of_mem_support_contextLaw π hk.le
        ((PMF.mem_support_iff _ _).2 hx)
      have hl' : (x.1 : ℕ) = k := hl
      have hc : Fin.clamp ((x.1 : ℕ) + 1) H = Fin.clamp (k + 1) H := by rw [hl']
      change (p x * ((P x.1 x.2 (π x)).map fun s' ↦ (Fin.clamp (x.1 + 1) H, s')) x').toReal = _
      rw [map_mk_apply, hc, ENNReal.toReal_mul]
      split_ifs
      · rw [hlr, hl']
      · simp
  rw [ContextualDecisionProcess.contextLaw, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    sum_congr rfl fun x _ ↦ hterm x]
  split_ifs
  · simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [sum_mul]; exact sum_congr rfl fun x _ ↦ by ring
  · simp

/-- **For an episodic Markov decision process on a finite set $\mathcal S$ of states, with
rewards in $[0, 1]$ that may depend on the step, a law $b_0$ of the first state, a horizon $H$ and
transition laws that factor at every step $h$ through $d \ge 1$ coordinates,
$P_h(s' \mid s, a) = \sum_{i < d} \varphi_h(s, a)_i\, \mu_h(s')_i$, with
$\lVert \varphi_h(s, a) \rVert_2 \le B$ for all $h$, $s$ and $a$ and
$\sum_{s'} \lVert \mu_h(s') \rVert_2 \le B'$ for every $h$, and for every class of value
functions on the pairs of a level and a state, each with a policy and with $|f(x, a)| \le C$ for
all contexts $x$ and actions $a$, the Bellman rank of its episodic process with a norm parameter
$\zeta \ge 2C+1$ and $\zeta \ge BB'(2C+1)$ is at most $d$.** The factorization takes, at a step
$h \ge 1$, the mean feature vector $\mathbb E\, \varphi_{h-1}(s_{h-1}, a_{h-1})$ of the step before
under the roll-in policy and the vector $\sum_{s'} \mu_{h-1}(s') \mathcal E_{(h, s')}(f, \pi_f, h)$,
and at the first step one coordinate. A process whose transition laws do not depend on the step is
the case $\varphi_h = \varphi$ and $\mu_h = \mu$.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual], in
substance. -/
theorem bellmanRank_episodicProcess_le_of_lowRank (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)
    (hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1) (b₀ : PMF S) {H d : ℕ} (hd : 0 < d)
    (pol : ((Fin (H + 1) × S) → A → ℝ) → (Fin (H + 1) × S) → A)
    (𝓕 : Set ((Fin (H + 1) × S) → A → ℝ)) {B B' C ζ : ℝ}
    {φ : ℕ → S → A → Fin d → ℝ} {μ : ℕ → S → Fin d → ℝ}
    (hlr : ∀ h s a s', (P h s a s').toReal = ∑ i, φ h s a i * μ h s' i)
    (hφ : ∀ h s a, Real.sqrt (∑ i, φ h s a i ^ 2) ≤ B)
    (hμ : ∀ h, ∑ s', Real.sqrt (∑ i, μ h s' i ^ 2) ≤ B')
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : 2 * C + 1 ≤ ζ) (hζ' : B * B' * (2 * C + 1) ≤ ζ) :
    (episodicProcess P r hr b₀ H).bellmanRank pol 𝓕 ζ ≤ d := by
  classical
  set M := episodicProcess P r hr b₀ H with hM
  obtain ⟨x₀, -⟩ := M.init.support_nonempty
  set i₀ : Fin d := ⟨0, hd⟩ with hi₀
  set ν : ((Fin (H + 1) × S) → A → ℝ) → ℕ → Fin d → ℝ := fun f' h i ↦
    if h = 0 then (if i = i₀ then 1 else 0)
    else ∑ x, (M.contextLaw (pol f') (h - 1) x).toReal * φ (h - 1) x.2 (pol f' x) i with hν
  set ξ : ((Fin (H + 1) × S) → A → ℝ) → ℕ → Fin d → ℝ := fun f h i ↦
    if h = 0 then
      (if i = i₀ then ∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x else 0)
    else ∑ s', μ (h - 1) s' i * M.contextBellmanError f (pol f) h (Fin.clamp h H, s') with hξ
  have hcard : M.bellmanRank pol 𝓕 ζ ≤ Fintype.card (Fin d) → M.bellmanRank pol 𝓕 ζ ≤ d := by
    simp
  refine hcard (ContextualDecisionProcess.bellmanRank_le_card_of_sum M pol 𝓕 ζ (w := ν)
    (e := ξ) (fun h hh f' hf' f hf ↦ ?_) (fun h hh f' hf' f hf ↦ ?_))
  · rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [M.bellmanError_eq_sum f (pol f') (pol f) 0, sum_eq_single i₀, hν, hξ]
      · simp [ContextualDecisionProcess.contextLaw]
      · intro i _ hne
        simp [hν, hξ, hne]
      · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hν, hξ, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ite_false]
      have hstep := fun x' ↦ contextLaw_succ_episodicProcess (r := r) (hr := hr) (b₀ := b₀) hlr
        (pol f') (by omega : k < H) x'
      simp only [← hM] at hstep
      rw [M.bellmanError_eq_sum f (pol f') (pol f) (k + 1), Fintype.sum_prod_type]
      simp_rw [hstep, ite_mul, zero_mul]
      rw [sum_comm]
      simp_rw [sum_ite_eq', mem_univ, ite_true]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun s' _ ↦ sum_congr rfl fun x _ ↦ by ring
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC f hf x₀ (pol f x₀))
    have hcbe : ∀ x, |M.contextBellmanError f (pol f) h x| ≤ 2 * C + 1 := fun x ↦
      ContextualDecisionProcess.abs_contextBellmanError_le_of_abs_le M (hC f hf) (pol f) h x
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have hν0 : ∑ i, ν f' 0 i ^ 2 = 1 := by
        rw [sum_eq_single i₀]
        · simp [hν]
        · intro i _ hne
          simp [hν, hne]
        · simp
      have hξ0 : ∑ i, ξ f 0 i ^ 2 =
          (∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x) ^ 2 := by
        rw [sum_eq_single i₀]
        · simp [hξ]
        · intro i _ hne
          simp [hξ, hne]
        · simp
      have hc : |∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x| ≤ 2 * C + 1 := by
        calc |∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x|
            ≤ ∑ x, |(M.init x).toReal * M.contextBellmanError f (pol f) 0 x| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, (M.init x).toReal * (2 * C + 1) := by
              refine sum_le_sum fun x _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hcbe x) ENNReal.toReal_nonneg
          _ = 2 * C + 1 := by
              rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
      rw [hν0, hξ0, Real.sqrt_one, one_mul, Real.sqrt_sq_eq_abs]
      exact hc.trans hζ
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hν, hξ, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ite_false]
      have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (hφ 0 x₀.2 (pol f' x₀))
      have hnu : Real.sqrt (∑ i, (∑ x, (M.contextLaw (pol f') k x).toReal *
          φ k x.2 (pol f' x) i) ^ 2) ≤ B := by
        refine (ContextualDecisionProcess.sqrt_sum_sq_comb_le
          (fun x ↦ (M.contextLaw (pol f') k x).toReal)
          (fun x ↦ φ k x.2 (pol f' x))).trans ?_
        calc ∑ x, |(M.contextLaw (pol f') k x).toReal| * Real.sqrt (∑ i, φ k x.2 (pol f' x) i ^ 2)
            ≤ ∑ x, (M.contextLaw (pol f') k x).toReal * B := by
              refine sum_le_sum fun x _ ↦ ?_
              rw [abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hφ k x.2 (pol f' x)) ENNReal.toReal_nonneg
          _ = B := by
              rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
      have hxi : Real.sqrt (∑ i, (∑ s', μ k s' i *
          M.contextBellmanError f (pol f) (k + 1) (Fin.clamp (k + 1) H, s')) ^ 2) ≤
            (2 * C + 1) * B' := by
        have hcomb := ContextualDecisionProcess.sqrt_sum_sq_comb_le (ι := Fin d) (κ := S)
          (fun s' ↦ M.contextBellmanError f (pol f) (k + 1) (Fin.clamp (k + 1) H, s'))
          (fun s' i ↦ μ k s' i)
        have hswap : ∀ i, (∑ s', μ k s' i *
            M.contextBellmanError f (pol f) (k + 1) (Fin.clamp (k + 1) H, s')) =
            ∑ s', M.contextBellmanError f (pol f) (k + 1) (Fin.clamp (k + 1) H, s') * μ k s' i :=
          fun i ↦ sum_congr rfl fun s' _ ↦ by ring
        rw [sum_congr rfl fun i _ ↦ by rw [hswap i]]
        refine hcomb.trans ?_
        calc ∑ s', |M.contextBellmanError f (pol f) (k + 1) (Fin.clamp (k + 1) H, s')| *
              Real.sqrt (∑ i, μ k s' i ^ 2)
            ≤ ∑ s', (2 * C + 1) * Real.sqrt (∑ i, μ k s' i ^ 2) :=
              sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_right (hcbe _) (Real.sqrt_nonneg _)
          _ = (2 * C + 1) * ∑ s', Real.sqrt (∑ i, μ k s' i ^ 2) := by rw [mul_sum]
          _ ≤ (2 * C + 1) * B' := mul_le_mul_of_nonneg_left (hμ k) (by linarith)
      calc Real.sqrt (∑ i, (∑ x, (M.contextLaw (pol f') k x).toReal * φ k x.2 (pol f' x) i) ^ 2) *
            Real.sqrt (∑ i, (∑ s', μ k s' i *
              M.contextBellmanError f (pol f) (k + 1) (Fin.clamp (k + 1) H, s')) ^ 2)
          ≤ B * ((2 * C + 1) * B') := mul_le_mul hnu hxi (Real.sqrt_nonneg _) hB
        _ = B * B' * (2 * C + 1) := by ring
        _ ≤ ζ := hζ'

end Level

end Cslib.Algorithms.Lean.MarkovDecision

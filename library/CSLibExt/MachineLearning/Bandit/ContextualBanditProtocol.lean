/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Expected regret in contextual bandits with side information

In each round of a contextual bandit, a context $X_t$ and a vector $r_t$ of rewards of the arms are
drawn together, independently of the other rounds and with a common law $P$. A learner sees the
context, chooses an arm $A_t$ and sees only the reward $r_{t, A_t}$ of that arm. How much does it
lose against the best policy of a class, a map from contexts to arms?

* `history`, `arm`: for a decision rule $\beta$, which chooses the arm of round $t$ from the
  observed triples of the earlier rounds, the context of round $t$ and the learner's own randomness,
  the observations of the first $t$ rounds and the arm of round $t$.
* `runLaw`: the law of a run: the rounds are independent with law $P$, and the learner's randomness
  has its own law, independent of the rounds.
* `policyReward`: the mean reward $R(h) = \mathbb E_{(X, r) \sim P}[r_{h(X)}]$ of a policy $h$.
* `totalReward`, `expectedReward`: the reward collected in the first $T$ rounds, and its mean.
* `regret`: the expected regret $\Delta R(\beta, H, T) =
  \sup_{h \in H} (T R(h) - \mathbb E[\sum_{t < T} r_{t, A_t}])$ against a class $H$ of policies.
* `measurable_history`, `measurable_arm`, `measurable_totalReward`: a measurable decision rule
  gives measurable observations, arms and rewards.
* `policyReward_mem_Icc`, `regret_eq`: with rewards in $[0, 1]$, the mean reward of every policy
  lies in $[0, 1]$, and for a nonempty class the regret is $T \sup_{h \in H} R(h)$ minus the
  expected reward.

**Reading.** Rounds are numbered from $0$, so the first $T$ rounds are the rounds $t < T$. A run is
a pair: the sequence of the context and reward vectors of all rounds, and the learner's randomness.
The decision rule reads only the triples (context, arm, reward of that arm) of the earlier rounds,
so the rewards of the arms not chosen are never seen.

## References

* J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits with Side
  Information, Advances in Neural Information Processing Systems 20 (2007).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ContextualBandit

open Finset MeasureTheory

variable {𝒳 A U : Type*}

/-- **For a decision rule $\beta$, which maps a round $t$, the observed triples of the rounds before
$t$, the context of round $t$ and the learner's randomness $u$ to an arm, the history of a run is
empty before round $0$, and the history of the first $t + 1$ rounds appends to the history of the
first $t$ rounds the triple of the context $X_t$, the arm $A_t$ chosen by $\beta$ in round $t$ and
the reward $r_{t, A_t}$ of that arm.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1
to 2.3. Introduced here as notation. -/
def history (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) :
    (t : ℕ) → (ℕ → 𝒳 × (A → ℝ)) × U → Fin t → 𝒳 × A × ℝ
  | 0, _ => Fin.elim0
  | t + 1, ω => Fin.snoc (history β t ω)
      ((ω.1 t).1, β t (history β t ω) (ω.1 t).1 ω.2,
        (ω.1 t).2 (β t (history β t ω) (ω.1 t).1 ω.2))

/-- **For a decision rule $\beta$, the arm of round $t$ of a run is the arm that $\beta$ chooses
from the history of the first $t$ rounds, the context of round $t$ and the learner's randomness.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1
to 2.3. Introduced here as notation. -/
def arm (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) (t : ℕ)
    (ω : (ℕ → 𝒳 × (A → ℝ)) × U) : A :=
  β t (history β t ω) (ω.1 t).1 ω.2

/-- **For a decision rule $\beta$, the history of the first $t + 1$ rounds is the history of the
first $t$ rounds followed by the triple of the context $X_t$, the arm $A_t$ of round $t$ and the
reward $r_{t, A_t}$.**

Source: derived here. -/
theorem history_succ (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) (t : ℕ)
    (ω : (ℕ → 𝒳 × (A → ℝ)) × U) :
    history β (t + 1) ω =
      Fin.snoc (history β t ω) ((ω.1 t).1, arm β t ω, (ω.1 t).2 (arm β t ω)) :=
  rfl

/-- **For a decision rule $\beta$ and a horizon $T$, the total reward of a run is
$\sum_{t < T} r_{t, A_t}$, the sum of the rewards of the arms chosen in the first $T$ rounds.**

Source: introduced here as notation. -/
def totalReward (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) (T : ℕ)
    (ω : (ℕ → 𝒳 × (A → ℝ)) × U) : ℝ :=
  ∑ t ∈ range T, (ω.1 t).2 (arm β t ω)

variable [MeasurableSpace 𝒳] [MeasurableSpace U]

/-- **For a probability measure $P$ on the pairs of a context and a reward vector, the mean reward
of a policy $h$ from contexts to arms is $R(h) = \mathbb E_{(X, r) \sim P}[r_{h(X)}]$.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1
to 2.3. Introduced here as notation. -/
noncomputable def policyReward (P : Measure (𝒳 × (A → ℝ))) (h : 𝒳 → A) : ℝ :=
  ∫ p, p.2 (h p.1) ∂P

/-- **For a probability measure $P$ on the pairs of a context and a reward vector and a probability
measure $\nu$ on the learner's randomness, the law of a run is the product of the law of a sequence
of independent pairs, each with law $P$, and of $\nu$.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1
to 2.3. Introduced here as notation. -/
noncomputable def runLaw (P : Measure (𝒳 × (A → ℝ))) (ν : Measure U) :
    Measure ((ℕ → 𝒳 × (A → ℝ)) × U) :=
  (Measure.infinitePi fun _ : ℕ => P).prod ν

/-- **For a probability measure $P$ on the pairs of a context and a reward vector and a probability
measure $\nu$ on the learner's randomness, the law of a run is a probability measure.**

Source: derived here. -/
instance isProbabilityMeasure_runLaw (P : Measure (𝒳 × (A → ℝ))) [IsProbabilityMeasure P]
    (ν : Measure U) [IsProbabilityMeasure ν] : IsProbabilityMeasure (runLaw P ν) := by
  unfold runLaw
  infer_instance

/-- **For a probability measure $P$ on the pairs of a context and a reward vector, a probability
measure $\nu$ on the learner's randomness, a decision rule $\beta$ and a horizon $T$, the expected
reward is $\mathbb E[\sum_{t < T} r_{t, A_t}]$ under the law of a run.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1
to 2.3. Introduced here as notation. -/
noncomputable def expectedReward (P : Measure (𝒳 × (A → ℝ)))
    (ν : Measure U) (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) (T : ℕ) : ℝ :=
  ∫ ω, totalReward β T ω ∂runLaw P ν

/-- **For a probability measure $P$ on the pairs of a context and a reward vector, a probability
measure $\nu$ on the learner's randomness, a decision rule $\beta$, a class $H$ of policies and a
horizon $T$, the expected regret is
$\Delta R(\beta, H, T) = \sup_{h \in H} (T R(h) - \mathbb E[\sum_{t < T} r_{t, A_t}])$, the
supremum taken in the real numbers.** For rewards in $[0, 1]$ and a nonempty class the values
under the supremum are bounded. For an empty class, and for values that are not bounded above,
the real supremum is $0$ by convention.

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1
to 2.3. Introduced here as notation. -/
noncomputable def regret (P : Measure (𝒳 × (A → ℝ))) (ν : Measure U)
    (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) (H : Set (𝒳 → A)) (T : ℕ) : ℝ :=
  ⨆ h : H, ((T : ℝ) * policyReward P h - expectedReward P ν β T)

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

omit [MeasurableSpace 𝒳] [MeasurableSpace U] in
/-- **For a countable set of arms with measurable singletons, a measurable map $f$ from a measurable
space to the reward vectors and a measurable map $a$ to the arms, the reward $f(\omega)_{a(\omega)}$
of the arm $a(\omega)$ is a measurable function of $\omega$.**

Source: derived here. -/
theorem measurable_eval_arm {Ω : Type*} [MeasurableSpace Ω] {f : Ω → A → ℝ} {a : Ω → A}
    (hf : Measurable f) (ha : Measurable a) : Measurable fun ω => f ω (a ω) := by
  have h : Measurable fun q : (A → ℝ) × A => q.1 q.2 :=
    measurable_from_prod_countable_left fun b => measurable_pi_apply b
  exact h.comp (hf.prodMk ha)

/-- **For measurable spaces of contexts and of learner's randomness, a countable set of arms with
measurable singletons and a decision rule $\beta$ that is measurable in the history, the context and
the randomness jointly for every round, the history of the first $t$ rounds is a measurable
function of the run, for every $t$.**

Source: derived here. -/
theorem measurable_history {β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A}
    (hβ : ∀ t, Measurable fun q : (Fin t → 𝒳 × A × ℝ) × 𝒳 × U => β t q.1 q.2.1 q.2.2) :
    ∀ t, Measurable (history β t)
  | 0 => measurable_const
  | t + 1 => by
    have ht := measurable_history hβ t
    have hx : Measurable fun ω : (ℕ → 𝒳 × (A → ℝ)) × U => (ω.1 t).1 :=
      measurable_fst.comp ((measurable_pi_apply t).comp measurable_fst)
    have ha : Measurable fun ω : (ℕ → 𝒳 × (A → ℝ)) × U => arm β t ω :=
      (hβ t).comp (ht.prodMk (hx.prodMk measurable_snd))
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [history_succ, Fin.snoc_last]
      exact hx.prodMk (ha.prodMk (measurable_eval_arm
        (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst)) ha))
    · simp only [history_succ, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp ht

/-- **For measurable spaces of contexts and of learner's randomness, a countable set of arms with
measurable singletons and a decision rule $\beta$ that is measurable in the history, the context and
the randomness jointly for every round, the arm of round $t$ is a measurable function of the run,
for every $t$.**

Source: derived here. -/
theorem measurable_arm {β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A}
    (hβ : ∀ t, Measurable fun q : (Fin t → 𝒳 × A × ℝ) × 𝒳 × U => β t q.1 q.2.1 q.2.2) (t : ℕ) :
    Measurable (arm β t) :=
  (hβ t).comp ((measurable_history hβ t).prodMk
    ((measurable_fst.comp ((measurable_pi_apply t).comp measurable_fst)).prodMk measurable_snd))

/-- **For measurable spaces of contexts and of learner's randomness, a countable set of arms with
measurable singletons and a decision rule $\beta$ that is measurable in the history, the context and
the randomness jointly for every round, the total reward of the first $T$ rounds is a measurable
function of the run, for every horizon $T$.**

Source: derived here. -/
theorem measurable_totalReward {β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A}
    (hβ : ∀ t, Measurable fun q : (Fin t → 𝒳 × A × ℝ) × 𝒳 × U => β t q.1 q.2.1 q.2.2) (T : ℕ) :
    Measurable (totalReward β T) :=
  Finset.measurable_sum _ fun t _ => measurable_eval_arm
    (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst)) (measurable_arm hβ t)

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace U] in
/-- **For a probability measure $P$ on the pairs of a context and a reward vector under which every
reward lies in $[0, 1]$ almost surely, the mean reward $R(h)$ of every policy $h$ lies in
$[0, 1]$.**

Source: derived here. -/
theorem policyReward_mem_Icc {P : Measure (𝒳 × (A → ℝ))} [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, ∀ a, p.2 a ∈ Set.Icc (0 : ℝ) 1) (h : 𝒳 → A) :
    policyReward P h ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae (hP.mono fun p hp => (hp _).1), ?_⟩
  have hn : ‖policyReward P h‖ ≤ 1 * P.real Set.univ :=
    norm_integral_le_of_norm_le_const (hP.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp _).1]
      exact (hp _).2)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans hn

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
/-- **For a probability measure $P$ on the pairs of a context and a reward vector under which every
reward lies in $[0, 1]$ almost surely, a probability measure $\nu$ on the learner's randomness, a
decision rule $\beta$, a nonempty class $H$ of policies and a horizon $T$, the expected regret is
$\Delta R(\beta, H, T) = T \sup_{h \in H} R(h) - \mathbb E[\sum_{t < T} r_{t, A_t}]$.**

Source: derived here. -/
theorem regret_eq {P : Measure (𝒳 × (A → ℝ))} [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, ∀ a, p.2 a ∈ Set.Icc (0 : ℝ) 1) (ν : Measure U)
    (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A) {H : Set (𝒳 → A)} (hH : H.Nonempty)
    (T : ℕ) :
    regret P ν β H T = T * (⨆ h : H, policyReward P h) - expectedReward P ν β T := by
  have : Nonempty H := hH.to_subtype
  have hbdd : BddAbove (Set.range fun h : H => (T : ℝ) * policyReward P h) :=
    ⟨T, by
      rintro _ ⟨h, rfl⟩
      exact mul_le_of_le_one_right (Nat.cast_nonneg T) (policyReward_mem_Icc hP h).2⟩
  rw [regret, Real.mul_iSup_of_nonneg (Nat.cast_nonneg T)]
  exact ((OrderIso.subRight (expectedReward P ν β T)).map_ciSup hbdd).symm

end Cslib.MachineLearning.Bandit.ContextualBandit

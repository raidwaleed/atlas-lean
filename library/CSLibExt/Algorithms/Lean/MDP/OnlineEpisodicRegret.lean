/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP
public import Mathlib.Data.Fin.Tuple.Take
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Online episodic learning and regret

A learner plays $K$ episodes of $H$ steps in an unknown episodic Markov decision process $M$ with
finitely many states and actions, rewards in $[0, 1]$ and transitions that may depend on the stage.
Before episode $k$ it draws a seed $\omega_k$ from a probability mass function $\rho$, afresh at
every episode, and chooses a deterministic Markov policy $\pi_k$ from the records of the earlier
episodes and the seeds $\omega_0, \dots, \omega_k$. The initial state
$x_k$ is given, by an adversary that sees the earlier episodes or drawn from a fixed law $\mu$, and
$\pi_k$ plays for $H$ steps. The regret after $K$ episodes is
$\sum_k (V_0^\star(x_k) - V_0^{\pi_k}(x_k))$, which lies in $[0, HK]$. The policy of an episode is
fixed before its initial state is revealed.

**Setting.** The process is the `CountableEpisodicMDP S A H` with `[Fintype S]` and `[Finite
A]`, its values `value` and optimal values `optimalValue`, with stages numbered from $0$: stage $h$
here is stage $h + 1$ of the numbering $1, \dots, H$. The learner's internal randomness lies in any
type $\Omega$: one element of it is drawn at the start of every episode from a law `ρ : PMF Ω`.
Policies are deterministic Markov policies, those of the
values of the episodic models.

* `Episode`, `Learner`, `ofSingleSeed`, `playedPolicy`, `StartRule`, `stochasticStart`,
  `adversarialStart`: the record of an episode, the policy chosen from the preceding records and
  the seeds drawn up to that episode, the learners that use the first seed alone, and start rules.
* `toEpisode`, `episodeLaw`, `protocolLaw`: the record, its law, and the joint law of the records
  of $K$ episodes and of their seeds $\omega_0, \dots, \omega_{K-1}$.
* `regret`, `playedRegret`, `averageGap`, `IsEpsOptimal`, `IsPACAfter`, `sampleComplexity`: the
  regret, its value on a run, the average gap under $\mu$, $\varepsilon$-optimality, correct output
  with probability at least $1-\delta$ at a prescribed budget $K$ under stochastic starts, and the
  least successful budget for the given instance, or $\infty$ if no budget succeeds.
* `value_le_optimalValue`, `optimalValue_mem_Icc`, `gap_mem_Icc`, `regret_mem_Icc`,
  `averageGap_mem_Icc`: for rewards in $[0, 1]$, $V_h^\pi \le V_h^\star \in [0, H - h]$, the regret
  lies in $[0, HK]$ and the average gap in $[0, H]$.

**Reading.** With at least one action, for each sequence of initial states, law $\mu$ and
$\varepsilon\ge0$, some policy repeated in every episode has zero regret from those states and
is $\varepsilon$-optimal under $\mu$ (tests).
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal

namespace CSLibExt.Algorithms.Lean.MDP.OnlineEpisodicRegret

/-- **The record of one episode of horizon $H$: for types $\mathcal{S}$ of states and $\mathcal{A}$
of actions, the states $x_0, \dots, x_H \in \mathcal{S}$, the actions
$a_0, \dots, a_{H-1} \in \mathcal{A}$ and the rewards $r_0, \dots, r_{H-1} \in \mathbb{R}$.** Stages
are numbered from $0$, as in the episodic models: stage $h$ here is stage $h + 1$ when the stages
are numbered $1, \dots, H$.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, which observes the states, actions and rewards of each
episode; written here as a record. -/
structure Episode (S A : Type*) (H : ℕ) where
  /-- The states $x_0, \dots, x_H$ of the episode. -/
  states : Fin (H + 1) → S
  /-- The actions $a_0, \dots, a_{H-1}$. -/
  actions : Fin H → A
  /-- The rewards $r_0, \dots, r_{H-1}$. -/
  rewards : Fin H → ℝ

/-- **A learner for episodes of horizon $H$ with internal randomness in a type $\Omega$: a map that
gives, for each episode $k \in \mathbb{N}$, the records of the $k$ earlier episodes and the seeds
$\omega_0, \dots, \omega_k \in \Omega$ of the episodes up to and including $k$, a deterministic
Markov policy $\pi = (\pi_0, \dots, \pi_{H-1})$, with $\pi_h : \mathcal{S} \to \mathcal{A}$.**
In the protocol the seed $\omega_k$ is drawn from a probability mass function $\rho$ at the start
of episode $k$, after the earlier episodes and before the initial state of episode $k$. A learner
that draws one seed before the first episode and uses it in every episode is the special case of a
policy that reads $\omega_0$ alone. The policy of episode $k$ is fixed before its initial state is
revealed. For $H \ge 1$ its first action is evaluated at that state.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, where the agent chooses the policy of each episode before the
episode starts; Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning*, arXiv:2307.13586v4, Section 2, where it is chosen from the data of the
earlier episodes. -/
structure Learner (S A : Type*) (H : ℕ) (Ω : Type*) where
  /-- The policy of episode $k$, from the earlier episodes and the seeds drawn up to episode
  $k$. -/
  policy : (k : ℕ) → (Fin k → Episode S A H) → (Fin (k + 1) → Ω) → Fin H → S → A

/-- **A start rule for episodes of horizon $H$: a map that gives, for each episode
$k \in \mathbb{N}$ and the records of the $k$ earlier episodes, a law on the states, that of the
initial state of episode $k$.** The seed is not a separate input to the rule.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2 (initial states chosen by an adversary), and Z. Zhang, Y. Chen,
J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online Reinforcement Learning*,
arXiv:2307.13586v4, Section 2 (initial states drawn from a fixed law); written here as one notion
for both. -/
def StartRule (S A : Type*) (H : ℕ) : Type _ := (k : ℕ) → (Fin k → Episode S A H) → PMF S

variable {S A Ω : Type*} {H : ℕ}

/-- **The stochastic start with law $\mu$: for a law $\mu$ on the states, the start rule that draws
the initial state of every episode from $\mu$, whatever the earlier episodes.** In the protocol,
this draw is independent of the earlier episodes and of the learner's randomness.

Source: in substance, Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of
Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2, the data collection with
$x_1^k \sim \mu$. -/
def stochasticStart (μ : PMF S) : StartRule S A H := fun _ _ => μ

/-- **The adversarial start of a map $\mathrm{adv}$: for a map $\mathrm{adv}$ that gives, for each
episode $k$ and the records of the $k$ earlier episodes, a state, the start rule whose initial state
of episode $k$ is $\mathrm{adv}(k, \text{earlier episodes})$.**

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, initial states chosen by an adversary. -/
noncomputable def adversarialStart (adv : (k : ℕ) → (Fin k → Episode S A H) → S) :
    StartRule S A H :=
  fun k past => PMF.pure (adv k past)

/-- **The learner of a rule that uses the seed of the first episode alone: for a map that gives,
for each episode $k \in \mathbb{N}$, the records of the $k$ earlier episodes and one element of
$\Omega$, a deterministic Markov policy, the learner whose policy of episode $k$ is that map
applied to the earlier episodes and to $\omega_0$.** The rule ignores the later seeds drawn by
the protocol.

Source: introduced here, as notation. -/
def ofSingleSeed (f : (k : ℕ) → (Fin k → Episode S A H) → Ω → Fin H → S → A) :
    Learner S A H Ω :=
  ⟨fun k past ω => f k past (ω 0)⟩

/-- **The policy played in episode $k$: for a learner $L$, a record $D$ of $K$ episodes, their
seeds $\omega_0, \dots, \omega_{K-1}$ and $k < K$, the policy that $L$ chooses for episode $k$
from the first $k$ episodes of $D$ and the seeds $\omega_0, \dots, \omega_k$.**

Source: introduced here, as notation. -/
def playedPolicy (L : Learner S A H Ω) {K : ℕ} (D : Fin K → Episode S A H) (ω : Fin K → Ω)
    (k : Fin K) : Fin H → S → A :=
  L.policy k (Fin.take k k.isLt.le D) (Fin.take (k + 1) k.isLt ω)

/-- **For a map that gives a deterministic Markov policy from the records of the earlier episodes
and one element of $\Omega$, every episode of the learner of that map plays the policy of the map
applied to the earlier episodes and to the seed $\omega_0$ of the first episode: for fixed
earlier records the policy depends on the seeds only through $\omega_0$.**

Source: derived here. -/
theorem playedPolicy_ofSingleSeed (f : (k : ℕ) → (Fin k → Episode S A H) → Ω → Fin H → S → A)
    {K : ℕ} (D : Fin K → Episode S A H) (ω : Fin K → Ω) (k : Fin K) :
    playedPolicy (ofSingleSeed f) D ω k =
      f k (Fin.take k k.isLt.le D) (ω ⟨0, Nat.zero_lt_of_lt k.isLt⟩) :=
  rfl

variable [Fintype S] [Finite A]

/-- **The record of the states $x_0, \dots, x_H$ under a policy: for an episodic Markov decision
process $M$ with finitely many states and actions, a deterministic Markov policy $\pi$ and states
$x_0, \dots, x_H$, the episode with these states, the actions $a_h = \pi_h(x_h)$ and the rewards
$r_h(x_h, a_h)$ of $M$.**

Source: introduced here, as notation. -/
def toEpisode (M : CountableEpisodicMDP S A H) (π : Fin H → S → A) (ω : Fin (H + 1) → S) :
    Episode S A H where
  states := ω
  actions h := π h (ω h.castSucc)
  rewards h := M.reward h (ω h.castSucc) (π h (ω h.castSucc))

/-- **The law of one episode: for an episodic Markov decision process $M$ with finitely many states
and actions, a deterministic Markov policy $\pi$ and a state $x$, the law of the record of the
states that $\pi$ generates from $x_0 = x$ in $M$, with
$x_{h+1} \sim P_h(\cdot \mid x_h, \pi_h(x_h))$, their actions and their rewards.**

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, which generates the states this way; built here from the
trajectory law of the episodic models. -/
noncomputable def episodeLaw (M : CountableEpisodicMDP S A H) (π : Fin H → S → A) (x : S) :
    PMF (Episode S A H) :=
  (M.trajectoryLaw π H 0 (zero_add H) x).map (toEpisode M π)

/-- **The law of the protocol: for an episodic Markov decision process $M$ with finitely many states
and actions, a learner $L$, a seed mass function $\rho$, a start rule and $K \in \mathbb{N}$, the
joint law of the records of $K$ episodes and their $K$ seeds. In episode $k$ a fresh seed
$\omega_k$ is drawn from $\rho$. The learner chooses the policy from the earlier records and
$\omega_0, \dots, \omega_k$ before the start rule draws the initial state given the earlier
records. The episode then follows this policy in $M$.** For $K=0$ the law is the point mass at
the empty record and empty seed tuple.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, and Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the
Sample Complexity of Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2, the two
protocols; written here as one law, built episode by episode. -/
noncomputable def protocolLaw (M : CountableEpisodicMDP S A H) (L : Learner S A H Ω)
    (ρ : PMF Ω) (start : StartRule S A H) :
    (K : ℕ) → PMF ((Fin K → Episode S A H) × (Fin K → Ω))
  | 0 => PMF.pure (Fin.elim0, Fin.elim0)
  | K + 1 => (protocolLaw M L ρ start K).bind fun p =>
      ρ.bind fun ω =>
        (start K p.1).bind fun x =>
          (episodeLaw M (L.policy K p.1 (Fin.snoc (α := fun _ => Ω) p.2 ω)) x).map fun e =>
            (Fin.snoc (α := fun _ => Episode S A H) p.1 e, Fin.snoc (α := fun _ => Ω) p.2 ω)

/-- **The regret of $K$ policies from $K$ initial states: for an episodic Markov decision process
$M$ with finitely many states and actions, deterministic Markov policies $\pi_0, \dots, \pi_{K-1}$
and states $x_0, \dots, x_{K-1}$, the sum $\sum_k (V_0^\star(x_k) - V_0^{\pi_k}(x_k))$ of the gaps
between the optimal values and the values of the policies in $M$.** Stage $0$ here is stage $1$ of
the one-based numbering. The summands compare expected returns in the true process, not observed
reward totals.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, the regret $\mathrm{Regret}(K)$. -/
noncomputable def regret (M : CountableEpisodicMDP S A H) {K : ℕ} (π : Fin K → Fin H → S → A)
    (x : Fin K → S) : ℝ :=
  ∑ k, (M.optimalValue 0 (x k) - M.value (π k) 0 (x k))

/-- **The regret of a run: for an episodic Markov decision process $M$ with finitely many states and
actions, a learner $L$ and an outcome of the protocol (a record of $K$ episodes and a seed tuple
$\omega \in \Omega^K$), the regret of the policies that $L$ played from the initial states of the
episodes.** Under the law of the protocol it is the random variable $\mathrm{Regret}(K)$.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2. -/
noncomputable def playedRegret (M : CountableEpisodicMDP S A H) (L : Learner S A H Ω) {K : ℕ}
    (p : (Fin K → Episode S A H) × (Fin K → Ω)) : ℝ :=
  regret M (playedPolicy L p.1 p.2) fun k => (p.1 k).states 0

/-- **The average gap of a policy under a law of initial states: for an episodic Markov decision
process $M$ with finitely many states and actions, a law $\mu$ on the states and a deterministic
Markov policy $\pi$, the number $\sum_x \mu(x) (V_0^\star(x) - V_0^\pi(x))$.**

Source: in substance, Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of
Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2, the criterion of
$\varepsilon$-optimality. -/
noncomputable def averageGap (M : CountableEpisodicMDP S A H) (μ : PMF S) (π : Fin H → S → A) :
    ℝ :=
  ∑ x, (μ x).toReal * (M.optimalValue 0 x - M.value π 0 x)

/-- **$\varepsilon$-optimality under a law of initial states: for an episodic Markov decision
process $M$ with finitely many states and actions, a law $\mu$ on the states and $\varepsilon$, a
deterministic Markov policy $\pi$ is $\varepsilon$-optimal when
$\sum_x \mu(x) (V_0^\star(x) - V_0^\pi(x)) \le \varepsilon$.**

Source: in substance, Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of
Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2. -/
def IsEpsOptimal (M : CountableEpisodicMDP S A H) (μ : PMF S) (ε : ℝ) (π : Fin H → S → A) :
    Prop :=
  averageGap M μ π ≤ ε

/-- **Probably approximately correct output after $K$ episodes: for an episodic Markov decision
process $M$ with finitely many states and actions, a learner $L$ with a law $\rho$ of its internal
randomness, a law $\mu$ of initial states, an output rule that gives a policy from the records of
$K$ episodes and their $K$ seeds, $\varepsilon$, $\delta$ and $K$, under the stochastic-start
protocol with law $\mu$ the output policy after $K$ episodes is $\varepsilon$-optimal with
probability at least $1 - \delta$.** The seed law $\rho$ is a probability mass function. The
comparison is defined for all real
parameters: it is automatic for $\delta\ge1$ and impossible for $\delta<0$.

Source: in substance, Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of
Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2, and O. D. Domingues, P. Ménard, E.
Kaufmann and M. Valko, *Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds
Revisited*, ALT 2021, PMLR 132, Section 2, Definitions 2 and 3. -/
def IsPACAfter (M : CountableEpisodicMDP S A H) (L : Learner S A H Ω) (ρ : PMF Ω) (μ : PMF S)
    (out : (K : ℕ) → (Fin K → Episode S A H) → (Fin K → Ω) → Fin H → S → A) (ε δ : ℝ)
    (K : ℕ) : Prop :=
  ENNReal.ofReal (1 - δ) ≤ (protocolLaw M L ρ (stochasticStart μ) K).toOuterMeasure
    {p | IsEpsOptimal M μ ε (out K p.1 p.2)}

/-- **The sample complexity in episodes: for an episodic Markov decision process $M$ with finitely
many states and actions, a learner $L$ with a law $\rho$ of its internal randomness, a law $\mu$ of
initial states, an output rule, $\varepsilon$ and $\delta$, the least budget $K$, including zero,
at which the output is $\varepsilon$-optimal with probability at least $1-\delta$ under stochastic
starts, or $\infty$ if none succeeds.** This is a minimum for the given process and start law.
It is zero for $\delta\ge1$ and infinite for $\delta<0$.

Source: in substance, Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of
Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2, the number of episodes the learner
uses. -/
noncomputable def sampleComplexity (M : CountableEpisodicMDP S A H) (L : Learner S A H Ω)
    (ρ : PMF Ω) (μ : PMF S)
    (out : (K : ℕ) → (Fin K → Episode S A H) → (Fin K → Ω) → Fin H → S → A) (ε δ : ℝ) : ℕ∞ :=
  ⨅ (K : ℕ) (_ : IsPACAfter M L ρ μ out ε δ K), (K : ℕ∞)

/-! ### Values and regret -/

variable (M : CountableEpisodicMDP S A H)

/-- **For an episodic Markov decision process with finitely many states and actions, every
deterministic Markov policy $\pi$, stage $h \in \{0, \dots, H\}$ and state $x$ satisfy
$V_h^\pi(x) \le V_h^\star(x)$.**

Source: derived here, from the definition of the optimal value as a supremum over the finitely many
policies. -/
theorem value_le_optimalValue (π : Fin H → S → A) (h : Fin (H + 1)) (x : S) :
    M.value π h x ≤ M.optimalValue h x :=
  le_ciSup (Finite.bddAbove_range fun π' : Fin H → S → A => M.value π' h x) π

/-- **For an episodic Markov decision process with finitely many states and actions and rewards in
$[0, 1]$, the optimal value at every stage $h \in \{0, \dots, H\}$ and state lies in $[0, H - h]$.**
With no policy (no action and $H \ge 1$) it is the empty supremum $0$.

Source: derived here, from the bounds $0 \le V_h^\pi \le H - h$. -/
theorem optimalValue_mem_Icc (h : Fin (H + 1)) (x : S) :
    M.optimalValue h x ∈ Set.Icc (0 : ℝ) (H - h) :=
  ⟨Real.iSup_nonneg fun π => (CountableEpisodicMDP.value_mem_Icc (M := M) π h x).1,
    Real.iSup_le (fun π => (CountableEpisodicMDP.value_mem_Icc (M := M) π h x).2)
      (sub_nonneg.2 (by exact_mod_cast Nat.le_of_lt_succ h.isLt))⟩

/-- **For an episodic Markov decision process with finitely many states and actions and rewards in
$[0, 1]$, every deterministic Markov policy $\pi$ and state $x$ have
$V_0^\star(x) - V_0^\pi(x) \in [0, H]$.**

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, where each summand of the regret lies in $[0, H]$. -/
theorem gap_mem_Icc (π : Fin H → S → A) (x : S) :
    M.optimalValue 0 x - M.value π 0 x ∈ Set.Icc (0 : ℝ) H := by
  have h₁ := value_le_optimalValue M π 0 x
  have h₂ := (optimalValue_mem_Icc M 0 x).2
  have h₃ := (CountableEpisodicMDP.value_mem_Icc (M := M) π (0 : Fin (H + 1)) x).1
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h₂
  exact ⟨sub_nonneg.2 h₁, by linarith⟩

/-- **For an episodic Markov decision process with finitely many states and actions and rewards in
$[0, 1]$, every $K$ deterministic Markov policies and $K$ initial states have regret in $[0, HK]$.**
The bound holds for every sequence of policies and initial states, so on every run of both
protocols.

Source: in substance, C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, where each summand lies in $[0, H]$. -/
theorem regret_mem_Icc {K : ℕ} (π : Fin K → Fin H → S → A) (x : Fin K → S) :
    regret M π x ∈ Set.Icc (0 : ℝ) (H * K) := by
  refine ⟨Finset.sum_nonneg fun k _ => (gap_mem_Icc M (π k) (x k)).1, ?_⟩
  calc regret M π x ≤ ∑ _k : Fin K, (H : ℝ) :=
        Finset.sum_le_sum fun k _ => (gap_mem_Icc M (π k) (x k)).2
    _ = H * K := by simp [mul_comm]

/-- **For an episodic Markov decision process with finitely many states and actions and rewards in
$[0, 1]$, every law $\mu$ on the states and deterministic Markov policy $\pi$ have average gap
$\sum_x \mu(x)(V_0^\star(x) - V_0^\pi(x))$ in $[0, H]$.**

Source: derived here. -/
theorem averageGap_mem_Icc (μ : PMF S) (π : Fin H → S → A) :
    averageGap M μ π ∈ Set.Icc (0 : ℝ) H := by
  have hμ := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one μ
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
    (gap_mem_Icc M π x).1, ?_⟩
  calc averageGap M μ π ≤ ∑ x, (μ x).toReal * H :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (gap_mem_Icc M π x).2 ENNReal.toReal_nonneg
    _ = H := by rw [← Finset.sum_mul, hμ, one_mul]

end CSLibExt.Algorithms.Lean.MDP.OnlineEpisodicRegret

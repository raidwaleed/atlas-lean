/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Modified Monotonic Value Propagation

Modified Monotonic Value Propagation (MVP) is an optimistic model-based algorithm for episodic MDPs
with stage-dependent transitions and random rewards. It estimates each triple $(s, a, h)$ of a
state, an action and a step only from a doubling batch of its visits, computes optimistic action
values from these estimates by backward induction, and plays their greedy policy. Each quantity
used in episode $k$ is a function of the episodes before $k$.

* `Episode`, with `Episode.state`, `Episode.action` and `Episode.reward`: the states, actions and
  rewards of an episode.
* `visitCount`, `batchStart`, `batchEnd`, `latestBatch` and `batchCount`: the visit counts
  $N^{\mathrm{all},k}_h(s, a)$, the latest closed batch of each triple and its size
  $N^k_h(s, a)$.
* `rewardEstimate`, `secondMomentEstimate` and `transitionEstimate`: the estimates
  $\hat r^k_h(s, a)$, $\hat\sigma^k_h(s, a)$ and $\hat P^k_{s,a,h}$ from the latest closed batch.
* `variance`, `confidence`, `bonus` and `backup`: the bonus $b^k_h(s, a)$ and the optimistic backup.
* `valueToGo`, `value`, `actionValue` and `policy`: the optimistic values $V^k_h$ and $Q^k_h$ and
  the greedy policy $\pi^k$.
* `value_last`, `value_castSucc`, `value_castSucc_eq` and `actionValue_le_policy`: $V^k_H = 0$,
  $V^k_h(s) = \max_a Q^k_h(s, a) = Q^k_h(s, \pi^k_h(s))$ for $h < H$.

The run of the algorithm in an environment is
`CSLibExt.MachineLearning.MonotonicValuePropagation.Run`.

## Conventions

* Steps $h = 0, \dots, H - 1$, states $0, \dots, S - 1$, actions $0, \dots, A - 1$ and episodes
  are counted from $0$; step $h$ here is step $h + 1$ of the source, and $V^k_H = 0$ is its
  $V_{H+1} \equiv 0$.
* A visit is numbered by $1$ plus the number of earlier visits of the triple. After $n \ge 1$
  visits, with $2^i \le n < 2^{i+1}$, the latest closed batch holds the visits numbered
  $2^{i-1} + 1, \dots, 2^i$ for $i \ge 1$ and the first visit for $i = 0$.
* The quantities before episode $k$ are computed from the latest batches closed before episode $k$.
  The source recomputes them after each episode in which some batch closed; as the estimates change
  only when a batch closes, the two agree. Before the first batch of a triple closes, the estimates
  are $\hat r = \hat\sigma = 0$ and $\hat P = \frac1S \mathbf 1$, and $n = 1$ in the bonus, as in
  the source.
* The policy takes the first maximizing action, where the source takes any maximizer.
* The variance $\mathbb V(p, v)$ is defined for every vector $p$.

## References

* [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
  Reinforcement Learning* (Section 3, Algorithm 1 with (19) and (20), Remark 1, the variance
  notation (13) and the iterates at the start of Section 4)][zhang2023settling],
  arXiv:2307.13586v4.
-/

@[expose] public section

namespace Cslib.MachineLearning.MonotonicValuePropagation

open Finset

/-- **An episode of an episodic MDP with $S$ states, $A$ actions and horizon $H$: the states
$s_0, \dots, s_H$, the actions $a_0, \dots, a_{H-1}$ and the rewards $r_0, \dots, r_{H-1}$, the
action $a_h$ being taken in the state $s_h$ at step $h$, which yields the reward $r_h$ and leads to
the state $s_{h+1}$.** An episode is the triple of these three sequences.

Source: introduced here as notation. -/
abbrev Episode (S A H : ℕ) : Type :=
  (Fin (H + 1) → Fin S) × (Fin H → Fin A) × (Fin H → ℝ)

/-- **The state $s_h$ of an episode at step $h \le H$.**

Source: introduced here as notation. -/
def Episode.state {S A H : ℕ} (e : Episode S A H) : Fin (H + 1) → Fin S :=
  e.1

/-- **The action $a_h$ of an episode at step $h < H$.**

Source: introduced here as notation. -/
def Episode.action {S A H : ℕ} (e : Episode S A H) : Fin H → Fin A :=
  e.2.1

/-- **The reward $r_h$ of an episode at step $h < H$.**

Source: introduced here as notation. -/
def Episode.reward {S A H : ℕ} (e : Episode S A H) : Fin H → ℝ :=
  e.2.2

variable {S A H : ℕ}

/-- **The visit count of a triple before an episode: for a sequence $d$ of episodes, an episode
$k$, a step $h < H$, a state $s$ and an action $a$, the number $N^{\mathrm{all},k}_h(s, a)$ of the
episodes $k' < k$ that take the action $a$ in the state $s$ at step $h$.**

Source: introduced here as notation. -/
def visitCount (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) : ℕ :=
  ((range k).filter fun k' ↦ (d k').state h.castSucc = s ∧ (d k').action h = a).card

/-- **The first visit number, minus one, of the latest closed batch after $n$ visits: for
$2^i \le n < 2^{i+1}$ the latest batch closed at the visit numbered $2^i$ and holds the visits
numbered $2^{i-1} + 1, \dots, 2^i$ for $i \ge 1$, and the first visit alone for $i = 0$; this is
$2^{i-1}$ for $i \ge 1$ and $0$ for $i = 0$.** For $n = 0$ it is $0$.

Source: introduced here as notation. -/
def batchStart (n : ℕ) : ℕ :=
  if Nat.log 2 n = 0 then 0 else 2 ^ (Nat.log 2 n - 1)

/-- **The last visit number of the latest closed batch after $n \ge 1$ visits: the largest power
of $2$ at most $n$, the visit count at which the batch closed.** For $n = 0$ it is $1$.

Source: introduced here as notation. -/
def batchEnd (n : ℕ) : ℕ :=
  2 ^ Nat.log 2 n

/-- **The latest closed batch of a triple before an episode: for a sequence $d$ of episodes, an
episode $k$, a step $h$, a state $s$ and an action $a$, the episodes $k' < k$ that take $a$ in $s$
at step $h$ as a visit whose number lies in the latest batch closed before episode $k$: with
$n = N^{\mathrm{all},k}_h(s, a)$ visits before episode $k$, the visits numbered from
$\mathrm{start}(n) + 1$ to $\mathrm{end}(n)$, the visit of episode $k'$ being numbered
$N^{\mathrm{all},k'}_h(s, a) + 1$.** It is empty when the triple has not been visited.

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1, Remark 1)][zhang2023settling]. -/
def latestBatch (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) :
    Finset ℕ :=
  (range k).filter fun k' ↦ (d k').state h.castSucc = s ∧ (d k').action h = a ∧
    batchStart (visitCount d k h s a) < visitCount d k' h s a + 1 ∧
    visitCount d k' h s a + 1 ≤ batchEnd (visitCount d k h s a)

/-- **The size of the latest closed batch: the number $N^k_h(s, a)$ of episodes in the latest
closed batch of the triple $(s, a, h)$ before episode $k$, and $1$ if the triple has not been
visited.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Section 4)][zhang2023settling]. -/
def batchCount (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) : ℕ :=
  max (latestBatch d k h s a).card 1

/-- **The reward estimate of a triple: the mean $\hat r^k_h(s, a)$ of the rewards received at
step $h$ by the episodes of the latest closed batch of $(s, a, h)$ before episode $k$, and $0$ if
the triple has not been visited.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def rewardEstimate (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) : ℝ :=
  (∑ k' ∈ latestBatch d k h s a, (d k').reward h) / (latestBatch d k h s a).card

/-- **The second-moment estimate of a triple: the mean $\hat\sigma^k_h(s, a)$ of the squared
rewards received at step $h$ by the episodes of the latest closed batch of $(s, a, h)$ before
episode $k$, and $0$ if the triple has not been visited.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def secondMomentEstimate (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) : ℝ :=
  (∑ k' ∈ latestBatch d k h s a, (d k').reward h ^ 2) / (latestBatch d k h s a).card

/-- **The transition estimate of a triple: the fraction $\hat P^k_{s,a,h}(s')$ of the episodes of
the latest closed batch of $(s, a, h)$ before episode $k$ whose state at step $h + 1$ is $s'$, and
the uniform value $1/S$ if the triple has not been visited.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1 and Section 4)][zhang2023settling]. -/
noncomputable def transitionEstimate (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) (s' : Fin S) : ℝ :=
  if latestBatch d k h s a = ∅ then 1 / S else
    ((latestBatch d k h s a).filter fun k' ↦ (d k').state h.succ = s').card /
      (latestBatch d k h s a).card

/-- **The variance of a vector under a weight vector: for $p, v \in \mathbb R^S$,
$\mathbb V(p, v) = \langle p, v^2 \rangle - \langle p, v \rangle^2$, with $v^2$ the entrywise
square.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Eq. (13))][zhang2023settling]. -/
def variance (p v : Fin S → ℝ) : ℝ :=
  ∑ s, p s * v s ^ 2 - (∑ s, p s * v s) ^ 2

/-- **The confidence parameter of modified Monotonic Value Propagation:
$\delta' = \delta / (200 S A H^2 K^2)$, for $S$ states, $A$ actions, horizon $H$, $K$ episodes and
a confidence $\delta$.** It is $0$ when $S$, $A$, $H$ or $K$ is $0$.

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def confidence (S A H K : ℕ) (δ : ℝ) : ℝ :=
  δ / (200 * S * A * H ^ 2 * K ^ 2)

/-- **The bonus of modified Monotonic Value Propagation: for a sequence $d$ of episodes, an episode
$k$, a step $h$, a pair $(s, a)$ and a vector $v$ of next-step values, with $n = N^k_h(s, a)$ and
$L = \log(1/\delta')$,
$b = c_1 \sqrt{\mathbb V(\hat P, v) L / n} + c_2 \sqrt{(\hat\sigma - \hat r^2) L / n} + c_3 HL/n$,
where $\hat P$, $\hat r$ and $\hat\sigma$ are the estimates of the triple and $c_1 = 460/9$,
$c_2 = 2\sqrt 2$, $c_3 = 544/9$.** The square root of a negative number is $0$, and the
logarithm of $x \ne 0$ is $\log|x|$, with $\log 0 = 0$.

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Eq. (19))][zhang2023settling]. -/
noncomputable def bonus (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) (v : Fin S → ℝ) : ℝ :=
  460 / 9 * Real.sqrt (variance (transitionEstimate d k h s a) v *
      Real.log (1 / confidence S A H K δ) / batchCount d k h s a) +
    2 * Real.sqrt 2 * Real.sqrt ((secondMomentEstimate d k h s a - rewardEstimate d k h s a ^ 2) *
      Real.log (1 / confidence S A H K δ) / batchCount d k h s a) +
    544 / 9 * H * Real.log (1 / confidence S A H K δ) / batchCount d k h s a

/-- **The optimistic backup of modified Monotonic Value Propagation: for a vector $v$ of next-step
values, $\min\{\hat r^k_h(s, a) + \langle \hat P^k_{s,a,h}, v \rangle + b^k_h(s, a),\ H\}$, with
the bonus computed from $v$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Eq. (20))][zhang2023settling]. -/
noncomputable def backup (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (v : Fin S → ℝ) (s : Fin S) (a : Fin A) : ℝ :=
  min (rewardEstimate d k h s a + ∑ s', transitionEstimate d k h s a s' * v s' +
    bonus K δ d k h s a v) H

/-! ### When the estimates change -/

/-- **The visit count grows by one exactly at the visits: for a sequence $d$ of episodes, an
episode $k$, a step $h$, a state $s$ and an action $a$, $N^{\mathrm{all},k+1}_h(s, a)$ is
$N^{\mathrm{all},k}_h(s, a) + 1$ if episode $k$ takes $a$ in $s$ at step $h$, and
$N^{\mathrm{all},k}_h(s, a)$ otherwise.**

Source: derived here. -/
theorem visitCount_succ (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) : visitCount d (k + 1) h s a = visitCount d k h s a +
      if (d k).state h.castSucc = s ∧ (d k).action h = a then 1 else 0 := by
  unfold visitCount
  rw [range_add_one, filter_insert]
  split_ifs with hv
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- **The visit count does not decrease: for a sequence $d$ of episodes, a step $h$, a state $s$,
an action $a$ and episodes $k \le k'$,
$N^{\mathrm{all},k}_h(s, a) \le N^{\mathrm{all},k'}_h(s, a)$.**

Source: derived here. -/
theorem visitCount_mono (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A)
    {k k' : ℕ} (hk : k ≤ k') : visitCount d k h s a ≤ visitCount d k' h s a :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 hk))

/-- **The latest closed batch changes only when a batch closes: for a sequence $d$ of episodes,
an episode $k$, a step $h$, a state $s$ and an action $a$, the latest closed batch of $(s, a, h)$
before episode $k + 1$ is the one before episode $k$, unless episode $k$ visits the triple and its
visit count $N^{\mathrm{all},k+1}_h(s, a)$ is then a power of $2$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling], in substance. -/
theorem latestBatch_succ_eq (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A)
    (hne : ¬ (visitCount d k h s a < visitCount d (k + 1) h s a ∧
      ∃ i, visitCount d (k + 1) h s a = 2 ^ i)) :
    latestBatch d (k + 1) h s a = latestBatch d k h s a := by
  have hsucc := visitCount_succ d k h s a
  have hb : batchStart (visitCount d (k + 1) h s a) = batchStart (visitCount d k h s a) ∧
      batchEnd (visitCount d (k + 1) h s a) = batchEnd (visitCount d k h s a) ∧
      ¬ ((d k).state h.castSucc = s ∧ (d k).action h = a ∧
        batchStart (visitCount d (k + 1) h s a) < visitCount d k h s a + 1 ∧
        visitCount d k h s a + 1 ≤ batchEnd (visitCount d (k + 1) h s a)) := by
    by_cases hv : (d k).state h.castSucc = s ∧ (d k).action h = a
    · simp only [hv, and_self, ↓reduceIte] at hsucc
      have hpow : ¬ ∃ i, visitCount d k h s a + 1 = 2 ^ i := fun hi ↦ hne ⟨by omega, hsucc ▸ hi⟩
      have hn : visitCount d k h s a ≠ 0 := fun h0 ↦ hpow ⟨0, by simp [h0]⟩
      have hle := Nat.pow_log_le_self 2 hn
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (visitCount d k h s a)
      have hlog : Nat.log 2 (visitCount d k h s a + 1) = Nat.log 2 (visitCount d k h s a) := by
        refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
        rcases (Nat.succ_le_of_lt hlt).lt_or_eq with h1 | h1
        · exact h1
        · exact absurd ⟨_, h1⟩ hpow
      rw [hsucc]
      refine ⟨by simp only [batchStart, hlog], by simp only [batchEnd, hlog], fun hc ↦ ?_⟩
      simp only [batchEnd, hlog] at hc
      omega
    · simp only [hv, ↓reduceIte, add_zero] at hsucc
      rw [hsucc]
      exact ⟨rfl, rfl, fun hc ↦ hv ⟨hc.1, hc.2.1⟩⟩
  unfold latestBatch
  rw [range_add_one, filter_insert]
  simp only [hb.2.2, ↓reduceIte]
  rw [hb.1, hb.2.1]

/-- **The estimates of a triple change at most $1 + \log_2 K$ times: for a sequence $d$ of episodes,
a step $h$, a state $s$, an action $a$ and a number $K$ of episodes, the episodes $k < K$ after
which one of $\hat r_h(s, a)$, $\hat\sigma_h(s, a)$ and $\hat P_{s,a,h}$ changes, that is, with
$\hat r^{k+1}_h(s, a) \ne \hat r^k_h(s, a)$, $\hat\sigma^{k+1}_h(s, a) \ne \hat\sigma^k_h(s, a)$
or $\hat P^{k+1}_{s,a,h} \ne \hat P^k_{s,a,h}$, number at most $1 + \lfloor \log_2 K \rfloor$; after
each of them the visit count of the triple is a power of $2$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling], in substance. -/
theorem card_estimateChanges_le (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A)
    (K : ℕ) :
    ((range K).filter fun k ↦ (rewardEstimate d (k + 1) h s a,
        secondMomentEstimate d (k + 1) h s a, transitionEstimate d (k + 1) h s a) ≠
      (rewardEstimate d k h s a, secondMomentEstimate d k h s a,
        transitionEstimate d k h s a)).card ≤ Nat.log 2 K + 1 := by
  classical
  set C := (range K).filter fun k ↦ visitCount d k h s a < visitCount d (k + 1) h s a ∧
    ∃ i, visitCount d (k + 1) h s a = 2 ^ i
  have hsub : ((range K).filter fun k ↦ (rewardEstimate d (k + 1) h s a,
        secondMomentEstimate d (k + 1) h s a, transitionEstimate d (k + 1) h s a) ≠
      (rewardEstimate d k h s a, secondMomentEstimate d k h s a,
        transitionEstimate d k h s a)) ⊆ C := by
    intro k hk
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    by_contra hc
    apply hk.2
    have he := latestBatch_succ_eq d k h s a hc
    have hP : transitionEstimate d (k + 1) h s a = transitionEstimate d k h s a := by
      funext s'
      simp only [transitionEstimate, he]
    simp only [rewardEstimate, secondMomentEstimate, hP, he]
  refine (card_le_card hsub).trans ?_
  have hmaps : ∀ k ∈ C, Nat.log 2 (visitCount d (k + 1) h s a) ∈ range (Nat.log 2 K + 1) := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    rw [mem_range, Nat.lt_succ_iff]
    refine Nat.log_mono_right ((card_filter_le _ _).trans ?_)
    rw [card_range]
    omega
  have hinj : Set.InjOn (fun k ↦ Nat.log 2 (visitCount d (k + 1) h s a)) C := by
    intro k₁ hk₁ k₂ hk₂ he
    simp only [C, coe_filter] at hk₁ hk₂
    obtain ⟨-, hl₁, i₁, hi₁⟩ := hk₁
    obtain ⟨-, hl₂, i₂, hi₂⟩ := hk₂
    simp only [hi₁, hi₂, Nat.log_pow (by norm_num : 1 < 2)] at he
    subst he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := visitCount_mono d h s a (by omega : k₁ + 1 ≤ k₂)
      omega
    · have := visitCount_mono d h s a (by omega : k₂ + 1 ≤ k₁)
      omega
  calc C.card ≤ (range (Nat.log 2 K + 1)).card :=
        card_le_card_of_injOn _ (fun k hk ↦ hmaps k hk) hinj
    _ = Nat.log 2 K + 1 := card_range _

/-! ### The bonus before the first batch closes -/

/-- **The level of the bonus is at least $1$: for $S, A, H, K \ge 1$ and $0 < \delta \le 1$,
$\delta' = \delta / (200 S A H^2 K^2) \le 1/200$ and $\log(1/\delta') \ge 1$.**

Source: derived here. -/
theorem one_le_log_inv_confidence (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) {K : ℕ} (hK : 0 < K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ Real.log (1 / confidence S A H K δ) := by
  have hS1 : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have hA1 : (1 : ℝ) ≤ A := Nat.one_le_cast.2 hA
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have hpos : 0 < confidence S A H K δ := by unfold confidence; positivity
  have hle : confidence S A H K δ ≤ 1 / 200 := by
    rw [confidence, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ S * A * H ^ 2 * K ^ 2 := by
      have h2 : (1 : ℝ) ≤ H ^ 2 := one_le_pow₀ hH1
      have h3 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK1
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
        _ ≤ S * A * H ^ 2 * K ^ 2 := by gcongr
    nlinarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he := Real.exp_one_lt_d9
  have h200 : (200 : ℝ) ≤ 1 / confidence S A H K δ := by
    rw [le_div_iff₀ hpos]
    linarith
  linarith

/-- **The bonus is nonnegative: for every sequence $d$ of episodes, episode $k$, triple
$(s, a, h)$ and vector $v$, $b^k_h(s, a) \ge 0$ as soon as $\log(1/\delta') \ge 0$.**

Source: derived here. -/
theorem bonus_nonneg (K : ℕ) {δ : ℝ} (hL : 0 ≤ Real.log (1 / confidence S A H K δ))
    (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A) (v : Fin S → ℝ) :
    0 ≤ bonus K δ d k h s a v := by
  unfold bonus
  positivity

/-- **Before the first batch closes, the bonus is at least $H$: let $S, A, H, K \ge 1$ and
$0 < \delta \le 1$. If the latest closed batch of $(s, a, h)$ before episode $k$ is empty, then for
every vector $v$ of next-step values $b^k_h(s, a) \ge \frac{544}{9} H \log(1/\delta') \ge H$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling], in substance. -/
theorem bonus_ge_of_latestBatch_eq_empty (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) {K : ℕ}
    (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {d : ℕ → Episode S A H} {k : ℕ} {h : Fin H}
    {s : Fin S} {a : Fin A} (he : latestBatch d k h s a = ∅) (v : Fin S → ℝ) :
    (H : ℝ) ≤ 544 / 9 * H * Real.log (1 / confidence S A H K δ) ∧
      544 / 9 * H * Real.log (1 / confidence S A H K δ) ≤ bonus K δ d k h s a v := by
  have hL := one_le_log_inv_confidence hS hA hH hK hδ0 hδ1
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hb : batchCount d k h s a = 1 := by simp [batchCount, he]
  refine ⟨by nlinarith, ?_⟩
  unfold bonus
  rw [hb, Nat.cast_one, div_one]
  have h1 : 0 ≤ 460 / 9 * Real.sqrt (variance (transitionEstimate d k h s a) v *
      Real.log (1 / confidence S A H K δ) / 1) := by positivity
  have h2 : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt ((secondMomentEstimate d k h s a -
      rewardEstimate d k h s a ^ 2) * Real.log (1 / confidence S A H K δ) / 1) := by positivity
  simp only [div_one] at h1 h2 ⊢
  linarith

variable [NeZero A]

/-- **The optimistic values with $j$ steps to go: $0$ for $j = 0$, and for $1 \le j \le H$ the
maximum over the actions of the optimistic backup at step $H - j$ of the values with $j - 1$ steps
to go; $0$ for $j > H$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def valueToGo (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) :
    ℕ → Fin S → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun s ↦ if hj : j < H then
      univ.sup' univ_nonempty fun a ↦
        backup K δ d k ⟨H - (j + 1), by omega⟩ (valueToGo K δ d k j) s a
    else 0

/-- **The optimistic value of modified Monotonic Value Propagation before episode $k$: for a step
$h \le H$ and a state $s$, $V^k_h(s)$ is the optimistic value with $H - h$ steps to go; it is $0$
at the end of the episode, $h = H$, and $\max_a Q^k_h(s, a)$ before.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def value (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin (H + 1))
    (s : Fin S) : ℝ :=
  valueToGo K δ d k (H - h) s

/-- **The optimistic action value of modified Monotonic Value Propagation before episode $k$: for a
step $h < H$ and a pair $(s, a)$, $Q^k_h(s, a) = \min\{u, H\}$ with
$u = \hat r^k_h(s, a) + \langle \hat P^k_{s,a,h}, V^k_{h+1} \rangle + b^k_h(s, a)$, the bonus
computed from $V^k_{h+1}$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Eq. (20))][zhang2023settling]. -/
noncomputable def actionValue (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (s : Fin S) (a : Fin A) : ℝ :=
  backup K δ d k h (value K δ d k h.succ) s a

/-- **Some action maximizes the optimistic action values: for every step $h < H$ and state $s$, the
set of the actions $a$ with $Q^k_h(s, a') \le Q^k_h(s, a)$ for every action $a'$ is nonempty, as
there are $A \ge 1$ actions.**

Source: derived here. -/
theorem nonempty_maximizers (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (s : Fin S) : (univ.filter fun a ↦ ∀ a',
      actionValue K δ d k h s a' ≤ actionValue K δ d k h s a).Nonempty := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (actionValue K δ d k h s) univ_nonempty
  exact ⟨a, mem_filter.2 ⟨mem_univ a, fun a' ↦ ha a' (mem_univ a')⟩⟩

/-- **The policy of modified Monotonic Value Propagation in episode $k$: at step $h$ and state $s$,
the first action, in the order of $\{0, \dots, A - 1\}$, that maximizes $Q^k_h(s, \cdot)$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling]. -/
noncomputable def policy (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (s : Fin S) : Fin A :=
  (univ.filter fun a ↦ ∀ a', actionValue K δ d k h s a' ≤ actionValue K δ d k h s a).min'
    (nonempty_maximizers K δ d k h s)

/-- **The optimistic value vanishes at the end of the episode: for a sequence of episodes with
$A \ge 1$ actions, $V^k_H(s) = 0$ for every state $s$.**

Source: derived here. -/
theorem value_last (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (s : Fin S) :
    value K δ d k (Fin.last H) s = 0 := by
  simp [value, valueToGo]

/-- **The optimistic value before the end of the episode is the largest optimistic action value: for
a sequence of episodes with $A \ge 1$ actions, $V^k_h(s) = \max_a Q^k_h(s, a)$ for every step
$h < H$ and state $s$.**

Source: derived here. -/
theorem value_castSucc (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (s : Fin S) :
    value K δ d k h.castSucc s = univ.sup' univ_nonempty (actionValue K δ d k h s) := by
  have hj : H - (h : ℕ) = (H - ((h : ℕ) + 1)) + 1 := by omega
  have hlt : H - ((h : ℕ) + 1) < H := by omega
  have he : (⟨H - (H - ((h : ℕ) + 1) + 1), by omega⟩ : Fin H) = h := Fin.ext (by simp; omega)
  simp only [value, Fin.val_castSucc, hj, valueToGo, hlt, dite_true, he]
  rfl

/-- **The policy of modified Monotonic Value Propagation is greedy: for a sequence of episodes with
$A \ge 1$ actions, at every step $h < H$ and state $s$, $Q^k_h(s, a) \le Q^k_h(s, \pi^k_h(s))$ for
every action $a$, so that $V^k_h(s) = Q^k_h(s, \pi^k_h(s))$.**

Source: derived here. -/
theorem actionValue_le_policy (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (s : Fin S) (a : Fin A) :
    actionValue K δ d k h s a ≤ actionValue K δ d k h s (policy K δ d k h s) := by
  unfold policy
  exact (mem_filter.1 (min'_mem _ (nonempty_maximizers K δ d k h s))).2 a

/-- **The optimistic value at a state is the optimistic action value of the policy: for a sequence
of episodes with $A \ge 1$ actions, for every step $h < H$ and state $s$,
$V^k_h(s) = Q^k_h(s, \pi^k_h(s))$.**

Source: derived here. -/
theorem value_castSucc_eq (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H)
    (s : Fin S) : value K δ d k h.castSucc s = actionValue K δ d k h s (policy K δ d k h s) := by
  rw [value_castSucc]
  exact le_antisymm (sup'_le _ _ fun a _ ↦ actionValue_le_policy K δ d k h s a)
    (le_sup' _ (mem_univ _))

omit [NeZero A] in
/-- **The estimated transition laws are nonnegative: for every sequence $d$ of episodes, episode
$k$ and triple $(s, a, h)$, $\hat P^k_{s,a,h}(s') \ge 0$ for every state $s'$.**

Source: derived here. -/
theorem transitionEstimate_nonneg (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S)
    (a : Fin A) (s' : Fin S) : 0 ≤ transitionEstimate d k h s a s' := by
  unfold transitionEstimate
  split_ifs <;> positivity

/-- **The optimistic values are nonnegative when the recorded rewards are: let $S, A, H, K \ge 1$
and $0 < \delta \le 1$. If every reward of the sequence $d$ of episodes is nonnegative, then
$Q^k_h(s, a) \ge 0$ and $V^k_h(s) \ge 0$ for every episode $k$, step, state and action.**

Source: derived here. -/
theorem value_nonneg (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) {K : ℕ} (hK : 0 < K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {d : ℕ → Episode S A H} (hrew : ∀ k' j, 0 ≤ (d k').reward j)
    (k : ℕ) :
    (∀ h s a, 0 ≤ actionValue K δ d k h s a) ∧ ∀ h s, 0 ≤ value K δ d k h s := by
  have hL : 0 ≤ Real.log (1 / confidence S A H K δ) :=
    zero_le_one.trans (one_le_log_inv_confidence hS hA hH hK hδ0 hδ1)
  have hstep : ∀ h : Fin H, (∀ s, 0 ≤ value K δ d k h.succ s) →
      ∀ s a, 0 ≤ actionValue K δ d k h s a := by
    intro h ih s a
    unfold actionValue backup
    refine le_min ?_ (Nat.cast_nonneg H)
    have hr : 0 ≤ rewardEstimate d k h s a := by
      unfold rewardEstimate
      exact div_nonneg (sum_nonneg fun k' _ ↦ hrew k' h) (Nat.cast_nonneg _)
    have hp : 0 ≤ ∑ s', transitionEstimate d k h s a s' * value K δ d k h.succ s' :=
      sum_nonneg fun s' _ ↦ mul_nonneg (transitionEstimate_nonneg d k h s a s') (ih s')
    linarith [bonus_nonneg K hL d k h s a (value K δ d k h.succ)]
  have hV : ∀ h s, 0 ≤ value K δ d k h s := by
    intro h
    induction h using Fin.reverseInduction with
    | last => intro s; rw [value_last]
    | cast h ih =>
      intro s
      rw [value_castSucc]
      exact (hstep h ih s 0).trans (le_sup' (actionValue K δ d k h s) (mem_univ 0))
  exact ⟨fun h ↦ hstep h fun s ↦ hV h.succ s, hV⟩

/-- **Before the first batch closes, the optimistic action value is $H$: let $S, A, H, K \ge 1$
and $0 < \delta \le 1$, and let every reward of the sequence $d$ of episodes be nonnegative. If the
latest closed batch of $(s, a, h)$ before episode $k$ is empty, then $Q^k_h(s, a) = H$.**

Source: [Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of Online
Reinforcement Learning* (Algorithm 1)][zhang2023settling], in substance. -/
theorem actionValue_eq_of_latestBatch_eq_empty (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) {K : ℕ}
    (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {d : ℕ → Episode S A H}
    (hrew : ∀ k' j, 0 ≤ (d k').reward j) {k : ℕ} {h : Fin H} {s : Fin S} {a : Fin A}
    (he : latestBatch d k h s a = ∅) : actionValue K δ d k h s a = H := by
  obtain ⟨h1, h2⟩ := bonus_ge_of_latestBatch_eq_empty hS hA hH hK hδ0 hδ1 he
    (value K δ d k h.succ)
  unfold actionValue backup
  refine min_eq_right ?_
  have hr : rewardEstimate d k h s a = 0 := by simp [rewardEstimate, he]
  have hp : 0 ≤ ∑ s', transitionEstimate d k h s a s' * value K δ d k h.succ s' :=
    sum_nonneg fun s' _ ↦ mul_nonneg (transitionEstimate_nonneg d k h s a s')
      ((value_nonneg hS hA hH hK hδ0 hδ1 hrew k).2 h.succ s')
  linarith

end Cslib.MachineLearning.MonotonicValuePropagation

# Pairs that can be visited twice in an episode have small rewards

Let $\mathcal{S}$ and $\mathcal{A}$ be finite sets with $S = |\mathcal{S}|$, let $P$ be a transition kernel, $R(s, a)$ a probability distribution on $[0, 1]$ for each pair $(s, a)$, $\mu$ an initial distribution and
$H \ge S$ a horizon. In an episode with stages $0, \dots, H - 1$, the initial state is drawn from $\mu$, actions are chosen by a
[history-dependent randomized policy](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
from the states and actions so far, and, conditionally on the full past $(s_0, a_0, r_0, \dots, s_{h-1}, a_{h-1}, r_{h-1}, s_h, a_h)$, including the earlier rewards, with $(s_h, a_h) = (s, a)$, the reward $r_h \sim R(s, a)$ and the next state $s_{h+1} \sim P(\cdot \mid s, a)$
are drawn independently, with a law that depends on the past only through $(s, a)$.
Assume that for every such policy $\sum_{h=0}^{H-1} r_h \le 1$ almost surely.

If some policy visits a pair $(s, a)$ at two different stages of one episode with positive probability, then $R(s, a)$ is concentrated on $[0, 2S/H]$.

This is a stationary version of the [episodic MDP](episodic-mdp-with-stage-dependent-transitions.md), with random rewards and the total reward of an episode bounded by $1$.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md), for the probability of a history as the product of the policy and transition probabilities along it, so that a history of positive probability has positive transition probabilities at each step.
- [A map to a smaller finite set has a collision](../../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md), for shortening a path of positive probability between two states to one without repeated states, of at most $S-1$ steps.): for erasing the loops of a stretch of a history of positive probability, which leaves a path without repeated states, of at most $S-1$ steps; it is applied to the stretch from the initial state to $s$, and to the return stretch from the next state $u$ after the first visit back to $s$, keeping the first step $s\to u$ with action $a$ (when $u=s$ the cycle is that self-loop).
- Conditionally on the full past, including earlier rewards, the reward and the next state are independent with law $R(s,a)\otimes P(\cdot\mid s,a)$, so the probability that a deterministic policy follows a given path and draws rewards in given sets at given stages is the product of $\mu$, the transition probabilities and the reward probabilities along it (plain text, from the model above); a product of positive reals is positive (Mathlib, `mul_pos`, `pow_pos`).
- For $x\ge1$, $x<\lfloor x\rfloor+1\le2\lfloor x\rfloor$ (Mathlib, `Nat.lt_floor_add_one`, `Nat.one_le_floor_iff`), so $0<x/2<\lfloor x\rfloor$ and $1/\lfloor x\rfloor<2/x$ (Mathlib, `one_div_lt_one_div_of_lt`); the floor is monotone and $\lfloor x-1\rfloor=\lfloor x\rfloor-1$ (Mathlib, `Nat.floor_le_floor`, `Nat.floor_sub_one`), for the number of visits.

## Expansion

- Formalize the statement.

## Sources

- The proof is derived here. The statement is Lemma 2.1 of Y. Li, R. Wang and L. F. Yang, "Settling the Horizon-Dependence of Sample Complexity in Reinforcement Learning", in the numbering of
  arXiv:2111.00633v1, <https://doi.org/10.1109/FOCS52979.2021.00097> (not read; unverified).

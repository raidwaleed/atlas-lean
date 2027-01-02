# Sound and transition-sound policies

Consider an [episodic Markov decision process](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md) with horizon $H$ and an initial state $s_1$; the rewards may be random, with values in $[0,1]$. Let $\mathcal S_h$ be the set of the states that some policy reaches at stage $h$ with positive probability. Let $v^\star_h$ and $q^\star_h$ be the optimal values from stage $h$ on, and $v^\pi_h$ the value of a randomized policy $\pi$ that depends on the stage and the current state only.

For $\delta\ge0$, the policy $\pi$ is *$\delta$-sound* if $v^\star_h(s)-v^\pi_h(s)\le\delta$ for all $h$ and $s\in\mathcal S_h$. For $\delta>0$ and $0<\zeta\le1$ it is *$(\delta,\zeta)$-transition-sound* if, for all $h$ and $s\in\mathcal S_h$, it plays at stage $h$ in $s$ with probability at most $\zeta$ an action $a$ with $v^\star_h(s)-q^\star_h(s,a)\ge\delta$.

1. If $\pi$ is $\delta$-sound with $\delta>0$, then it is $(\delta/\zeta,\zeta)$-transition-sound for every $0<\zeta\le1$.
2. If $\pi$ is $(\delta,\zeta)$-transition-sound, then it is $\bigl(H\delta+\tfrac12H(H+1)\zeta\bigr)$-sound.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

- [The value loss of a policy in an episodic MDP is the expected sum of its gaps](../../../performance-difference-lemma/episodic-value-loss-as-a-sum-of-gaps.md)
- [Markov abs pow](../../../../../../Probability/laws-of-large-numbers/classical-inequalities-and-limit-theorems/markov-abs-pow.md), for the exponent $1$

## Expansion

The identity that writes $v^\star_h(s)-v^\pi_h(s)$ as the expected sum of the gaps $v^\star_j(s_j)-q^\star_j(s_j,a_j)$ along a run of $\pi$ has a page, listed above; both items follow from it in a few lines. It remains to settle that page and to compare the statement with Proposition 6 of the source.

## Sources

- G. Weisz, P. Amortila and Cs. Szepesvári, "Exponential Lower Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions", Algorithmic Learning Theory (ALT 2021), PMLR 132:1237–1264; numbers from arXiv:2010.01374v2, <https://arxiv.org/abs/2010.01374v2>, Definitions 4 and 5 and Proposition 6 (not read; unverified). The proofs are derived here.

# Values in an empirical known state-action MDP

Let $M$ be a finite [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with states $\mathcal S$, actions $\mathcal A$, reward distributions on $[0,1]$ with means $r(s,a)$, transition laws $p(\cdot\mid s,a)$ and discount $0\le\gamma<1$. Let $U\colon\mathcal S\times\mathcal A\to[0,1/(1-\gamma)]$. For a set $K$ of state-action pairs, the *known state-action MDP* $M_K$ has the states of $M$ and one more state $z_{s,a}$ for each pair $(s,a)\notin K$. It has the rewards and transitions of $M$ on the pairs in $K$; a pair $(s,a)\notin K$ pays $(1-\gamma)U(s,a)$ and moves to $z_{s,a}$, which every action keeps in place with the same reward.

Run a learning algorithm in $M$, which chooses each action from the history. Let $m\ge1$. For a pair that is visited at least $m$ times during the run, let $\hat r(s,a)$ be the mean reward and $\hat p(\cdot\mid s,a)$ the vector of the frequencies of the next states at its first $m$ visits. For a set $K$ of such pairs let $\hat M_K$ be the MDP $M_K$ with $\hat r$ and $\hat p$ in place of $r$ and $p$ on the pairs in $K$.

Let $S$ and $A$ be the numbers of states and actions, let $\varepsilon>0$ and $0<\delta<1$, and suppose that

$$
m\ge\frac{8}{\varepsilon^2(1-\gamma)^4}\Bigl((S+1)\ln2+\ln\frac{SA}{\delta}\Bigr).
$$

Then, with probability at least $1-\delta$, for every set $K$ of pairs that are visited at least $m$ times, for every deterministic stationary policy $\pi$ and every state $s$,

$$
\bigl|V^\pi_{\hat M_K}(s)-V^\pi_{M_K}(s)\bigr|\le\varepsilon .
$$

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Value of a policy](../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)

## Proof depends on

- [Equality of the independent-table and online trajectory laws](../../online-regret-and-exploration/equality-of-the-independent-table-and-online-trajectory-laws.md): the run on a table of independent outcomes has the law of the run in $M$, and for a pair visited at least $m$ times the outcomes at its first $m$ visits are the first $m$ entries of its row. The first $m$ entries of each row are independent with the law of the pair unconditionally, as entries of the table; they are not claimed to be independent given the number of visits. The event of the statement is a measurable event of the run, so it has the same probability for both runs, the measure of its preimage under the common law (Mathlib, `MeasureTheory.Measure.map_apply`).
- The reward and next-state projections of the entries are measurable, so the rewards of one row are independent, and so are its next states (Mathlib, `measurable_fst`, `measurable_snd`, `ProbabilityTheory.iIndepFun.comp`).
- [L¹ deviation inequality for the empirical distribution](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md): $\Pr[\lVert\hat p-p\rVert_1\ge\varepsilon_p]\le2^Se^{-m\varepsilon_p^2/2}$ for the first $m$ next states of a row.
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md): $\Pr[|\hat r-r|\ge\varepsilon_r]\le2e^{-2m\varepsilon_r^2}$ for the first $m$ rewards of a row.
- The probability of a finite union is at most the sum, over the $SA$ pairs and the two estimates (Mathlib, `MeasureTheory.measureReal_biUnion_finset_le`); and $e^{-x}\le y$ for $x\ge\ln(1/y)$, $y>0$ (Mathlib, `Real.exp_le_exp`, `Real.exp_log`).
- [Model accuracy gives value accuracy](../../../simulation-lemma/abs-stoch-value-sub-stoch-value-le.md): two models with the same rewards in $[0,1]$ and transition laws within $\varepsilon_p$ in $L^1$ have values within $\gamma\varepsilon_p/(1-\gamma)^2$; applied to $\hat M_K$ and the model with the rewards of $\hat M_K$ and the transitions of $M_K$. On the pairs of $K$ the empirical rows $\hat p(\cdot\mid s,a)$, laws on the states of $M$, are extended by zero to the added states $z$, which keeps their $L^1$ distance to the true rows; on the pairs outside $K$ and at the added states the two models have the same rows.
- [Deterministic policy as a stochastic policy](../../../stochastic-policies-and-discounted-occupancy/of-det.md) and [compatibility with deterministic policies](../../../stochastic-policies-and-discounted-occupancy/stoch-value-of-det.md): a deterministic policy is the stochastic policy with point masses, with the same value, so the simulation lemma applies to it.
- [A policy's value satisfies its Bellman equation](../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-policy-value.md): for two models with the same transitions and rewards within $\varepsilon_r$, subtracting the two Bellman equations gives $d(s)=(\hat r-r)(s,\pi(s))+\gamma\sum_{s'}p(s'\mid s,\pi(s))\,d(s')$ for the difference $d$ of the values (Mathlib, `Finset.sum_sub_distrib`); by the triangle inequality for finite sums and the row sums $1$ (Mathlib, `Finset.abs_sum_le_sum_abs`), $\max|d|\le\varepsilon_r+\gamma\max|d|$, so $\max|d|\le\varepsilon_r/(1-\gamma)$.

## Expansion

- Formalize the high-probability bound.

## Sources

- ATLAS, [PAC-MDP theorem for optimistic greedy algorithms](pac-mdp-theorem-for-optimistic-algorithms.md), for the known state-action MDP only. The statement in this form is derived here.
- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, Section 3.2, Event A1 and Lemma 15, for the high-probability statement with an unspecified constant, and Lemma 12, attributed there to Strehl and Littman (2005), for the bound on the values of two models with close rewards and transition laws (not read; unverified). The explicit constant, the argument that the outcomes at the first $m$ visits of a pair are independent, and the form with the known state-action MDP are derived here.

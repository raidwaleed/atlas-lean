# Deviation of the empirical estimates of an MDP at random visit counts

Let $M$ be a finite [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) in which taking action $a$ in state $s$ yields a pair $(r,s')$ of a reward in $[0,1]$ and a next state, with joint law $\nu_{s,a}$. A learning algorithm started in a state $s_1$ chooses each action $a_t$ from the history $s_1,a_1,r_1,\dots,r_{t-1},s_t$, possibly with the help of a random variable $U$ that is drawn beforehand. Given $U$, the history and the current pair $(s,a)$, the outcome has the law $\nu_{s,a}$. Let $\bar r(s,a)$ be the mean reward and $p(\cdot\mid s,a)$ the law of the next state under $\nu_{s,a}$, and let $S$ be the number of states.

Fix a pair $(s,a)$ and $t\ge1$. Let $N$ be the number of visits to $(s,a)$ before step $t$, and, if $N\ge1$, let $\hat r$ be the mean of the rewards and $\hat p$ the vector of the frequencies of the next states observed at these visits. Then for all $\varepsilon_1,\dots,\varepsilon_{t-1}\ge0$

$$
\Pr\bigl[N\ge1,\ \lVert\hat p-p(\cdot\mid s,a)\rVert_1\ge\varepsilon_N\bigr]\le2^S\sum_{n=1}^{t-1}e^{-n\varepsilon_n^2/2},
$$

$$
\Pr\bigl[N\ge1,\ |\hat r-\bar r(s,a)|\ge\varepsilon_N\bigr]\le2\sum_{n=1}^{t-1}e^{-2n\varepsilon_n^2}.
$$

The bounds hold for every learning algorithm, although $N$ depends on the observed rewards and states.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

- [Equality of the independent-table and online trajectory laws](equality-of-the-independent-table-and-online-trajectory-laws.md): the run on the table has the same law as the run in $M$; and in the run on the table the outcomes at the $N$ visits are the first $N$ entries $(R_i,X_i)$ of the row $(s,a)$.
- Each of the two events is measurable in the run up to step $t$: it is the union over $n=1,\dots,t-1$ and over the finitely many sets of $n$ visit times of the event that exactly these steps visit $(s,a)$ and the estimates computed from their rewards and next states deviate by at least $\varepsilon_n$, each a measurable condition on finitely many state, action and reward coordinates (on $N=0$ the events are empty and no estimate or threshold is used). Two runs with the same law give a measurable event of the run the same probability, as both are the measure of its preimage under the image law (Mathlib, `MeasureTheory.Measure.map_apply`).
- The entries $(R_i,X_i)$, $i\ge1$, of one row are independent with law $\nu_{s,a}$. The coordinate projections $(r,s')\mapsto r$ and $(r,s')\mapsto s'$ are measurable (Mathlib, `measurable_fst`, `measurable_snd`), so the $R_i$ are independent and so are the $X_i$ (Mathlib, `ProbabilityTheory.iIndepFun.comp`); the law of each $X_i$ is the image of $\nu_{s,a}$ under the second projection, which is $p(\cdot\mid s,a)$ by definition, and each $R_i$ has the law of the reward, with values in $[0,1]$ and mean $\bar r(s,a)$ (Mathlib, `MeasureTheory.Measure.map_map`, for the image of an image law).
- At most $t-1$ steps come before step $t$, so $1\le N\le t-1$ on both events; each event is contained in the union over $n=1,\dots,t-1$ of the event that the first $n$ entries deviate by at least $\varepsilon_n$, and the probability of a finite union is at most the sum (Mathlib, `MeasureTheory.measureReal_mono`, `MeasureTheory.measureReal_biUnion_finset_le`).
- [L¹ deviation inequality for the empirical distribution](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md): for $X_1,\dots,X_n$ with $S$ possible values, the bound $2^Se^{-n\varepsilon_n^2/2}$.
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md): for $R_1,\dots,R_n$ in $[0,1]$, the bound $2e^{-2n\varepsilon_n^2}$.

## Expansion

- Formalize the two bounds.

## Sources

- ATLAS, [L¹ distance from the empirical frequencies of a sample to a vector](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/empirical-l1-dist.md), for the distance only. The statement is derived here.

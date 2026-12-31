# Bounds on the absorption time of an advantageous mutant on a graph

Let $G$ be a connected simple graph on $n \ge 2$ vertices with smallest degree $\delta$ and largest degree $\Delta$, and let $r > 1$.
In the
[birth-death Moran process](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
on $G$ with mutants of fitness $r$ and residents of fitness $1$, let $\tau$ be the number of steps until there are only mutants or
no mutants, counting the steps that change nothing. For every initial mutant set $S$,

$$
\mathbb{E}_S[\tau] \le \frac{r\, n \Delta^2}{r - 1} \sum_{v \notin S} \frac{1}{\deg v} \le \frac{r}{r - 1} \cdot \frac{n^2 \Delta^2}{\delta} .
$$

So $\mathbb{E}_S[\tau] < \frac{r}{r-1} n^4$ on every connected graph, and if $G$ is regular of degree $d$, then

$$
\mathbb{E}_S[\tau] \le \frac{r}{r - 1}\, d\, n^2 < \frac{r}{r-1}\, n^3 .
$$

## Expansion

- Formalize the statement.

## Depends on

- [Transition matrix of the birth-death Moran process with node-dependent fitness](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
- [Tail sum of the recursion outside a set](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md)

## Proof depends on

- [Drift of the degree potential in the birth-death Moran process for `r ≥ 1`](../../moran-processes-and-fixation-on-graphs/moran-fixation-on-undirected-graphs/sub-one-div-mul-drift-le.md), for $\sum_TP(S,T)\varphi(T)-\varphi(S)\ge\frac{r-1}{rn}\,\mathrm{Dr}(S,V\setminus S)$ with $\varphi(S)=\sum_{v\in S}1/\deg v$.
- [Additive drift theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time-le-of-drift.md), with $A=\{\emptyset,V\}$, $g(S)=\varphi(V)-\varphi(S)=\sum_{v\notin S}1/\deg v\ge0$ and $c=(r-1)/(rn\Delta^2)$, for the bound $g(S)/c$ on the tail sum.
- [First-step recursion outside a set](../../../../../Probability/markov-chains/foster-lyapunov-criteria/hitting-survival.md), [Finite-horizon law of a Markov chain with transition rewards](../../../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/path-law.md) and [Tail-sum formula for a random time](../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md), together with the [Markov chain path measure](../../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md), on which $\tau$ is defined and whose prefix probabilities are given by the finite-horizon law, for identifying the tail sum with $\mathbb E_S[\tau]$: the path-law page reads entry $(T,S)$ for a move from $S$ to $T$, so it is applied to the transpose $P^{\top}$ with reward law $\delta_0$, keeping the state coordinates, while $P$ itself is unchanged in the drift and the survival recursion; conditioning on the first step in that path law gives $\Pr_S(\tau>t+1)=\sum_TP(S,T)\Pr_T(\tau>t)$ for $S\notin A$, so by induction on $t$ the recursion is $\Pr_S(\tau>t)$; each event $\{\tau>t\}$ is a finite union of cylinder sets on the finite state space, hence measurable; and the expectation of $\tau$ is the sum of these probabilities. The tail sum and this expectation are sums in $[0,\infty]$ of nonnegative terms; the drift bound shows that they are at most the finite real $g(S)/c$, so they are finite; a finite lower integral makes $\tau$ almost surely finite (Mathlib, `MeasureTheory.ae_lt_top`), and the finite value equals the real expectation (plain text; Mathlib, `ne_top_of_le_ne_top`, `MeasureTheory.integral_eq_lintegral_of_nonneg_ae`, `ENNReal.ofReal_toReal`).
- [An edge leaves every nonempty proper vertex set of a preconnected graph](../../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-adj-of-mem-of-not-mem.md), for an edge between $S$ and $V\setminus S$ when $\emptyset\ne S\ne V$.
- The transition matrix has nonnegative entries and rows summing to $1$ for positive fitness (plain text; ATLAS, `Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix_mem_rowStochastic`); in a connected graph on $n\ge2$ vertices $1\le\deg v\le\Delta\le n-1$ (plain text; Mathlib, `SimpleGraph.Preconnected.degree_pos_of_nontrivial`, `SimpleGraph.degree_le_maxDegree`, `SimpleGraph.degree_lt_card_verts`); and $\mathrm{Dr}(S,V\setminus S)\ge1/\Delta^2$, as one of its nonnegative terms is $1/(\deg x\deg y)\ge1/\Delta^2$ (plain text; Mathlib, `Finset.single_le_sum`, `one_div_le_one_div_of_le`).
- The complement-sum identity $\varphi(V)=\varphi(S)+\sum_{v\notin S}1/\deg v$, and the cancellation of the constant $\varphi(V)$ by the unit row sums, $\sum_TP(S,T)(\varphi(V)-\varphi(T))=\varphi(V)-\sum_TP(S,T)\varphi(T)$ (plain text; Mathlib, `Finset.sum_add_sum_compl`, `Finset.sum_sub_distrib`, `Finset.sum_mul`).
- A sum of at most $n$ terms each at most $1/\delta$ is at most $n/\delta$ (plain text; Mathlib, `Finset.sum_le_card_nsmul`), $\delta\le\deg v$ for every vertex, and $\delta\ge1$, as $\delta$ is the degree of some vertex, which has a neighbour (plain text; Mathlib, `SimpleGraph.minDegree_le_degree`, `SimpleGraph.exists_minimal_degree_vertex`).

## Sources

- The result is derived here from the linked pages. A version with $n^3$ in place of $n \Delta^2$ is Theorem 9 of J. Díaz, L. A. Goldberg, G. B. Mertzios, D. Richerby, M. Serna and P. G. Spirakis, "Approximating fixation probabilities in the generalized Moran process", *Algorithmica* 69(1) (2014), 78–91, in the numbering of arXiv:1111.3321v3 (not read; unverified).

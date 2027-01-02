# $L_p$ performance bounds for approximate value iteration

Let $X$ and $A$ be the finite nonempty state and action sets of a [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
with real rewards $r(x, a)$, transition probabilities $p(x, a, y) \ge 0$ satisfying
$\sum_{y \in X} p(x, a, y) = 1$ for each $(x, a)$ (a [stochastic](../../../heuristic-search-and-planning/value-iteration/stochastic.md) process), and a discount factor $\gamma \in [0, 1)$. Write $T$ for the
[Bellman operator](../../../heuristic-search-and-planning/value-iteration/bellman.md),
$TW(x) = \max_{a \in A}\bigl[r(x, a) + \gamma \sum_{y \in X} p(x, a, y) W(y)\bigr]$ for $W : X \to \mathbb{R}$, $V^*$
for the [optimal value](../../../heuristic-search-and-planning/value-iteration/optimal-value.md), and $V^\pi$ for the
[value](../../../heuristic-search-and-planning/value-iteration/policy-value.md) of a policy $\pi : X \to A$. A policy $\pi$ is greedy with respect to $W$ if
$\pi(x) \in \arg\max_{a \in A}\bigl[r(x, a) + \gamma \sum_{y \in X} p(x, a, y) W(y)\bigr]$ for every $x \in X$.

For a probability measure $\mu$ on $X$ and a real number $p \ge 1$, the weighted $L_p$ seminorm of
$u : X \to \mathbb{R}$ is $\|u\|_{p,\mu} = \bigl(\sum_{x \in X} \mu(x) \lvert u(x) \rvert^p\bigr)^{1/p}$, and
$\|u\|_\infty = \max_{x \in X} \lvert u(x) \rvert$.

Let $\mu$ and $\nu$ be probability measures on $X$, let $p \ge 1$ and $\varepsilon$ be real numbers, let
$V_0, V_1, \dots : X \to \mathbb{R}$ be functions, and for each $n \ge 0$ let $\pi_n$ be a policy greedy with respect to
$V_n$. Suppose that the errors $\varepsilon_n = V_{n+1} - T V_n$ satisfy $\|\varepsilon_n\|_{p,\mu} \le \varepsilon$ for
every $n \ge 0$. Then:

1. if the [transition concentration coefficient](transition-concentration-coefficient.md) $C(\mu)$ is finite,

    $$
    \limsup_{n \to \infty} \|V^* - V^{\pi_n}\|_\infty \le \frac{2\gamma}{(1-\gamma)^2}\, C(\mu)^{1/p}\, \varepsilon;
    $$

2. if the [second-order discounted future-state concentration coefficient](second-order-future-state-concentration-coefficient.md) $C_2(\nu, \mu)$ is finite,

    $$
    \limsup_{n \to \infty} \|V^* - V^{\pi_n}\|_{p,\nu} \le \frac{2\gamma}{(1-\gamma)^2}\, C_2(\nu, \mu)^{1/p}\, \varepsilon.
    $$

## Proof sketch

For $\gamma = 0$ every greedy policy is optimal and both bounds read $0 \le 0$. Let $\gamma > 0$, and let $P^\pi$ be the
[transition matrix](../../../heuristic-search-and-planning/stochastic-shortest-path-problems/transition-matrix.md) of a policy $\pi$, with entries
$P^\pi(x, y) = p(x, \pi(x), y)$; the operator
$W \mapsto r(\cdot, \pi(\cdot)) + \gamma P^\pi W$ is the [Bellman operator of $\pi$](../../../heuristic-search-and-planning/value-iteration/policy-bellman.md), and
$\pi$ is greedy with respect to $W$ exactly when it sends $W$ to $TW$. Start from the
[componentwise bound](componentwise-bound-for-approximate-value-iteration.md), stated there for the iterates of an
approximation operator; its proof uses only the errors $\varepsilon_k$ and the greedy policies, so it holds for every
sequence $V_0, V_1, \dots$. It bounds
$V^* - V^{\pi_n}$ by a discounted sum of the vectors $\lvert \varepsilon_k \rvert$, $k < n$, and of
$\lvert V^* - V_0 \rvert$, each moved by products of transition matrices
and by $(I - \gamma P^{\pi_n})^{-1}$, which sends a reward to its [value](../stochastic-policies-and-discounted-occupancy/mrp-value.md) and
[nonnegative rewards to nonnegative values](../stochastic-policies-and-discounted-occupancy/mrp-value-nonneg.md). The term with $V_0$ tends to $0$.

For item 1, each row of a product of at least one transition matrix is a probability vector with entries at most
$C(\mu) \mu(y)$ (by [the bound on each ratio](transition-concentration-coefficient-le.md)), so by [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md) the product maps $\lvert \varepsilon_k \rvert$ to a function that is
at most $C(\mu)^{1/p} \varepsilon$ at every state. The factor $2\gamma/(1-\gamma)^2$ comes from
$\sum_{k=0}^{n-1} \gamma^{n-k} \le \gamma/(1-\gamma)$, from the two products in each term and from
$(I - \gamma P^{\pi_n})^{-1}$, which maps the constant $1$ to
[the constant $1/(1-\gamma)$](../stochastic-policies-and-discounted-occupancy/mrp-value-const.md).

For item 2, expand $(I - \gamma P^{\pi_n})^{-1} = \sum_{i \ge 0} \gamma^i (P^{\pi_n})^i$
([the value is the discounted sum](../stochastic-policies-and-discounted-occupancy/tendsto-mrp-value.md)). The row vector $\nu$ times a
product of $m \ge 1$ transition matrices has entries at most $c(m) \mu(y)$, where $c(m)$ is the
[future distribution coefficient](the-future-distribution-coefficient.md) at time $m$, finite because $C_2(\nu, \mu)$ is
(see [Future Weight Ratio le coefficient](future-weight-ratio-le-coefficient.md)), and the sum of the weights is controlled by
$\sum_{m \ge 1} m \gamma^{m-1} c(m) = C_2(\nu, \mu)/(1-\gamma)^2$; Jensen's inequality again gives the bound.

## Remarks

The source's claims beyond the statement above. The source takes deterministic rewards $r(x, a, y)$ received on the
transitions $(x, a) \to y$. Its values, Bellman operators and greedy policies are those above for the one-step expected reward
$\bar r(x, a) = \sum_{y \in X} p(x, a, y)\, r(x, a, y)$ in place of $r(x, a)$. It takes an approximation operator
$\mathcal{A} : \mathbb{R}^X \to \mathbb{R}^X$ and the approximate value iterates $V_{n+1} = \mathcal{A} T V_n$,
$n \ge 0$, from an initial value $V_0$; the statement above applies to them when their errors are
bounded as there, as it does to every such sequence $V_0, V_1, \dots$. Only the norms of the $\varepsilon_n$ enter, so the opposite sign convention
$\varepsilon_n = T V_n - V_{n+1}$ gives the same statement.

## Sources

- R. Munos, *Performance Bounds in $L_p$-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://inria.hal.science/inria-00124685v1/document), §1 (the norms, manuscript pp. 1–2), Preliminaries (manuscript p. 4), §5.1, Definition 5.1 (manuscript p. 9), and §5.2, Theorem 5.2, equations (5.4) and (5.5) (manuscript p. 10), and its proof (manuscript pp. 10–11). Definition 5.1 takes $C(\mu)$ and $C_2(\nu, \mu)$ in $\mathbb{R}_+ \cup \{+\infty\}$, and remarks that, as these coefficients enter its bounds, the cases of interest are those where they are finite (manuscript p. 9); the bounds are stated here for finite coefficients, so that their right-hand sides need no convention for the product $0 \cdot (+\infty)$ at $\gamma = 0$.

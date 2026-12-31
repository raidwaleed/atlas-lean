# Uniform bound for the inverse of $I-\tilde P$ on mean-zero functions

Fix a policy $\mu$ in the setting of the page on the [gradient of the average cost](average-cost-policy-gradient.md), with transition
probabilities $p(y\mid x,u)$ and stationary distribution $\eta(x,u)=\pi(x)\mu(u\mid x)$ of the chain $Y_k=(X_k,U_k)$ of states and actions,
whose transition matrix is $\tilde P\bigl((x,u),(y,v)\bigr)=p(y\mid x,u)\,\mu(v\mid y)$. Suppose that this chain is irreducible, so that
$\eta>0$. In $L^2(\eta)$, with norm $\|f\|=\bigl(\sum_{x,u}\eta\,f^2\bigr)^{1/2}$, let $\mathcal L_0$ be the space of functions $f$ with
$\sum_{x,u}\eta f=0$.

Suppose that there are a state $x^\ast$, an integer $n_0\ge1$ and a real $\varepsilon\in(0,1]$ such that for every pair $(x,u)$ the chain
started at $Y_0=(x,u)$ is at the state $x^\ast$ at some time $k$ with $1\le k\le n_0$ with probability at least $\varepsilon$.

**Theorem.** For every $f\in\mathcal L_0$,

$$
\|f\|\le\frac{n_0}{1-\sqrt{1-\varepsilon}}\,\bigl\|(I-\tilde P)f\bigr\|\le\frac{2n_0}{\varepsilon}\,\bigl\|(I-\tilde P)f\bigr\| .
$$

So the constant $\kappa$ of the page on the
[mean critic update of TD($\lambda$) for average costs](mean-critic-update-for-average-cost-td-lambda.md) can be taken to be
$2n_0/\varepsilon$. This bound is the same for all policies of a family for which the condition above holds with the same $x^\ast$, $n_0$
and $\varepsilon$.

## Depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md), for the setting
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Discrete Dynkin martingale for a bounded observable](../../../../../../Probability/markov-chains/markov-and-strong-markov-properties/martingale-dynkin.md)
- [Optional stopping for martingales at a bounded stopping time](../../../../../../Probability/martingales/optional-stopping-theorem/expected-stopped-value-eq-zero.md)
- [Markov property](../../../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-property-full.md), for the tail of the first visit time of $x^\ast$
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion separates the representation of a mean-zero function through its increments up to the first visit of $x^\ast$ from the
bound in $L^2(\eta)$.

## Sources

- The statement and its proof are derived here.

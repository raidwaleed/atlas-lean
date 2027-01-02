# Gradient of the average cost of a finite Markov decision problem

Let $\mathcal X$ and $\mathcal U$ be finite sets of states and actions, $p(y\mid x,u)$ transition probabilities and $c(x,u)$ real one-stage costs. Let $\Theta\subseteq\mathbb R^n$ be open, and for $\theta\in\Theta$ let $\mu_\theta(u\mid x)>0$ be a randomized policy that is differentiable in $\theta$. Suppose that the transition matrix $P_\theta(x,y)=\sum_u\mu_\theta(u\mid x)p(y\mid x,u)$ is irreducible for every $\theta$. Write $\pi_\theta$ for its stationary distribution, $\eta_\theta(x,u)=\pi_\theta(x)\mu_\theta(u\mid x)$, and

$$
\bar\alpha(\theta)=\sum_{x,u}\eta_\theta(x,u)c(x,u),\qquad \psi_\theta(x,u)=\nabla_\theta\ln\mu_\theta(u\mid x).
$$

Let $V_\theta$ be a solution of the Poisson equation $V_\theta(x)=\sum_u\mu_\theta(u\mid x)\bigl(c(x,u)-\bar\alpha(\theta)+\sum_yp(y\mid x,u)V_\theta(y)\bigr)$, which exists, and

$$
Q_\theta(x,u)=c(x,u)-\bar\alpha(\theta)+\sum_yp(y\mid x,u)V_\theta(y).
$$

The average cost $\bar\alpha$ is differentiable in $\Theta$, and $\nabla\bar\alpha(\theta)=\sum_{x,u}\eta_\theta(x,u)Q_\theta(x,u)\psi_\theta(x,u)$.

As $\mu_\theta>0$, $\eta_\theta\psi_\theta=\pi_\theta\nabla_\theta\mu_\theta$, so the gradient is $\sum_x\pi_\theta(x)\sum_uQ_\theta(x,u)\nabla_\theta\mu_\theta(u\mid x)$.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Poisson equation for a stochastic matrix with a unique stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/exists-sub-mul-vec-eq.md)

The library declaration `Cslib.Algorithms.Lean.MarkovDecision.Simplex.average_reward_policy_gradient` proves the formula at each point in a more general form: for any real normed parameter space, with uniqueness of the stationary distribution only at the point and any nearby selection of stationary distributions, and it also gives the convergence of that selection. It is a proof input for this page, not a statement of it at the same strength.

## Related results

- [Compatible approximation of the gradient of the average cost](compatible-approximation-for-the-average-cost-gradient.md)
- [Solutions of the Poisson equation of an irreducible chain differ by constants](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/poisson-solutions-of-an-irreducible-chain-differ-by-constants.md): replacing $V_\theta$ by $V_\theta+c$ replaces $Q_\theta$ by $Q_\theta+c$, as each transition row sums to one, and the gradient sum does not change, as the stationary mean of $\psi_\theta$ is zero

## Related topics

- [Policy gradient theorem](../../../policy-gradient-theorem.md), for discounted problems

## Expansion

The proof applies the library declaration named above at each $\theta$, with the unique stationary distributions of the irreducible chains. It remains to find the places of the average-cost formula in the two cited articles.

## Sources

- R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for reinforcement learning with function approximation*, NIPS 1999, Theorem 1 (not read; unverified), for the gradient formula.
- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, Assumption 2.1 (not read; unverified), for the setting.
- The form given here and its proof are derived here.

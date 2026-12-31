# Compatible approximation of the gradient of the average cost

Use the setting and the notation of the page on the [gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md): finite states and actions, policies $\mu_\theta(u\mid x)>0$ differentiable in $\theta\in\Theta$ with irreducible chains $P_\theta$, the stationary distribution $\pi_\theta$, $\eta_\theta(x,u)=\pi_\theta(x)\mu_\theta(u\mid x)$, the average cost $\bar\alpha$, the functions $\psi_\theta=\nabla_\theta\ln\mu_\theta$ and the differential action values $Q_\theta$.

Let $\theta\in\Theta$, let $q$ be a real function on $\mathcal X\times\mathcal U$ and $k$ a real number such that

$$
\sum_{x,u}\eta_\theta(x,u)\bigl(Q_\theta(x,u)-q(x,u)-k\bigr)\,\psi^i_\theta(x,u)=0
$$

for each component $\psi^i_\theta$ of $\psi_\theta$. Then

$$
\nabla\bar\alpha(\theta)=\sum_{x,u}\eta_\theta(x,u)\,q(x,u)\,\psi_\theta(x,u).
$$

In particular this holds for the orthogonal projection $q$ of $Q_\theta$ in $L^2(\eta_\theta)$ onto any linear subspace of the functions on $\mathcal X\times\mathcal U$ that contains the components of $\psi_\theta$.

## Depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md), for the setting

## Proof depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md)

## Related results

- [Policy gradient theorem](../../../policy-gradient-theorem.md), for discounted problems; the compatible approximation for a discounted objective is the declaration `Cslib.Algorithms.Lean.MarkovDecision.Simplex.hasFDerivAt_policyObjective_of_compatible`.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for reinforcement learning with function approximation*, NIPS 1999 (not read; unverified), for compatible function approximation.
- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, Assumption 2.1 (not read; unverified), for the setting.
- The form given here and its proof are derived here.

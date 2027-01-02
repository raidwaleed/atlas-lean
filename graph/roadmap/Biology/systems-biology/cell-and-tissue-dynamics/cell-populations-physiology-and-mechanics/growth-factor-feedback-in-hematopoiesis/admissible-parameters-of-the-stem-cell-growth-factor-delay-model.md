# Admissible parameters of the stem cell–growth factor delay model

Let $\delta,\mu,k,\gamma,\tau$ be real numbers, and let $g,f:\mathbb R\to\mathbb R$ and $\beta:\mathbb R^2\to\mathbb R$ be functions. They are called *admissible parameters* of the stem cell–growth factor delay model when all of the following hold:

- $\delta\ge0$, $\mu>0$, $k>0$, $\gamma\ge0$ and $\tau\ge0$;
- $g$ is continuously differentiable on $[0,\infty)$, $g(0)=0$, $g(Q)>0$ for every $Q>0$, and $Q\mapsto g(Q)/Q$ is nondecreasing on $(0,\infty)$;
- $f$ is continuously differentiable, positive and nonincreasing on $[0,\infty)$, and $f(M)\to0$ as $M\to\infty$;
- $\beta$ is continuously differentiable on $[0,\infty)\times[0,\infty)$; for every $Q\ge0$, $\beta(Q,0)=0$ and $E\mapsto\beta(Q,E)$ is nondecreasing on $[0,\infty)$; for every $E>0$, $Q\mapsto\beta(Q,E)$ is strictly decreasing on $[0,\infty)$;
- $\beta\!\left(Q,\tfrac1kf\!\left(\tfrac1\mu g(Q)\right)\right)\to0$ as $Q\to\infty$.

Derivatives at the boundary points of $[0,\infty)$ and of $[0,\infty)\times[0,\infty)$ are taken within these sets. The conditions leave the values of $g$, $f$ and $\beta$ at negative arguments free.

See [Solutions of the stem cell–growth factor delay model of hematopoiesis](solutions-of-the-stem-cell-growth-factor-delay-model.md) for the equations of the model.

## Remarks

The source's claims beyond the statement above. See [Inequalities for the differentiation flux in the stem cell–growth factor delay model](inequalities-for-the-differentiation-flux-in-the-stem-cell-growth-factor-delay-model.md) for consequences of the conditions on $g$. The condition $g(Q)>0$ for $Q>0$ holds for instance if $g'(0)>0$. The source asks that $g$ is nonnegative, and does not ask that $g(Q)>0$ for every $Q>0$. If $g$ vanishes on an interval $[0,a]$, then the root $Q^*$ of the equation on the page [Equilibria of the stem cell–growth factor delay model of hematopoiesis](equilibria-of-the-stem-cell-growth-factor-delay-model.md) can lie in this interval. Then $M^*=g(Q^*)/\mu=0$, and there is no steady state with three positive coordinates, although the inequality on that page holds. The last condition in the list above is the source's standing assumption (6).

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>

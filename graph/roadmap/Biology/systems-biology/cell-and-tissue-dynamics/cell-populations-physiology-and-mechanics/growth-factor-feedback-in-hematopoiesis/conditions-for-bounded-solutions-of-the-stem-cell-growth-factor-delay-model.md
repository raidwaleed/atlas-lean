# Conditions for bounded solutions of the stem cell–growth factor delay model

Let $\delta,\mu,k,\gamma,\tau$ and the functions $g$, $f$ and $\beta$ be admissible parameters of the stem cell–growth factor delay model, and let $g'(0)$ be the right derivative of $g$ at $0$.

For every triple of continuous functions $[-\tau,0]\to[0,\infty)$ the model has a solution $(Q,M,E)$ with this history. In particular its values are nonnegative for all $t\ge0$: a nonnegative history gives a nonnegative solution.

Suppose now that $\delta+g'(0)>0$ and that

$$
\lim_{Q\to\infty}\beta(Q,E)=0\qquad\text{for every } E\ge0 .
$$

Then every solution $(Q,M,E)$ of the model is bounded on $[-\tau,\infty)$.

## Expansion

Extend $g$, $f$ and $\beta$ to negative arguments by their values at $0$. The right-hand sides are then locally Lipschitz, so there is a solution of the three equations on a maximal interval. The first equation reads $Q'(t)=-a(t)\,Q(t)+b(t)$ with $b(t)=2e^{-\gamma\tau}\beta\big(Q(t-\tau),E(t-\tau)\big)\,Q(t-\tau)$ and $a=\delta+g(Q)/Q+\beta(Q,E)$ where $Q>0$, $a=\delta+\beta(Q,E)$ where $Q\le0$; the function $a$ is locally bounded. For $\tau>0$ one has $b\ge0$ on $[0,\tau]$, so $Q\ge0$ there, and so on step by step. For $\tau=0$ the function $b$ is a locally bounded multiple of $Q$, so $Q$ keeps the sign of $Q(0)$. The other two equations give $M'\ge-\mu M$ and $E'\ge-kE$, so $M$ and $E$ do not become negative either. The equation for $E$ and $f\le f(0)$ bound $E$ by a constant $\bar E$, and then $Q'(t)\le2\beta(0,\bar E)\,Q(t-\tau)$ bounds $Q$ on bounded intervals, and with it $M$. So the solution exists for all $t\ge0$.

For the second statement, the equation for $E$ and $f(M)\le f(0)$ bound $E$ on $[-\tau,\infty)$ by a constant $\bar E$. Put $a=\delta+g'(0)$. Since $\beta(Q,E)\le\beta(Q,\bar E)$ and $\beta(Q,\bar E)\to0$ as $Q\to\infty$, there is a constant $C$ with $2\beta(Q,E)\,Q\le C+\tfrac a2Q$ for all $Q\ge0$ and $0\le E\le\bar E$. With $g(Q)\ge g'(0)Q$ this gives $Q'(t)\le-aQ(t)+C+\tfrac a2Q(t-\tau)$ for $t\ge0$, so $Q$ is bounded by the larger of $2C/a$ and its maximum on $[-\tau,0]$. Then $g(Q)$ is bounded, and the equation for $M$ bounds $M$.

## Depends on

- [Solutions of the stem cell–growth factor delay model of hematopoiesis](solutions-of-the-stem-cell-growth-factor-delay-model.md)
- [Admissible parameters of the stem cell–growth factor delay model](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md)

## Proof depends on

None.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>

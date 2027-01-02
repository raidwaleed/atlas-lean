# Minimizing the ruin probability by investment and proportional reinsurance

Let $X^{01}_t = u + ct - \sum_{i=1}^{N_t} Y_i$ be a classical risk process: $c > 0$, $N$ a Poisson process of rate $\lambda > 0$, and $Y_1, Y_2, \dots$ independent of $N$, independent and identically distributed with a continuous distribution function $G$, $G(0) = 0$. Let $S_t = u + ct - X^{01}_t$ and let $Z_t = \exp\bigl(\sigma W_t + (\mu - \tfrac12 \sigma^2) t\bigr)$ with $\sigma, \mu > 0$ and $W$ a standard Brownian motion independent of $X^{01}$. Let the reinsurance premium rate $c : [0, 1] \to [0, \infty]$ be decreasing and continuous with $c(1) = 0$ and $\lim_{b \uparrow 1} c(b)/(1 - b) > 0$, such that for some $\underline b > 0$, $c(b) > c$ for $b < \underline b$ and $c(b) \le c$ for $b \ge \underline b$, and with $c(0) < \infty$ if $E[Y_1] = \infty$.

A strategy is a pair $(A, b)$ of processes predictable with respect to the smallest right-continuous filtration making $(X^{01}, W)$ adapted, with $A$ locally bounded, $b_t \in [0, 1]$, $c(b_t) < \infty$ and $\int_0^t c(b_s)\,ds < \infty$ for every $t$. The controlled surplus solves

$$dX_t = \bigl(c - c(b_t) + \mu A_t\bigr)\, dt + \sigma A_t\, dW_t - b_t\, dS_t, \qquad X_0 = u,$$

with ruin time $\tau = \inf\{t \ge 0 : X_t < 0\}$, and $\delta(u) = \sup_{(A, b)} P[\tau = \infty]$.

The Hamilton–Jacobi–Bellman equation of the problem, for a nondecreasing, twice continuously differentiable $f : [0, \infty) \to [0, \infty)$ extended by $f(x) = 0$ for $x < 0$, with one-sided derivatives at $0$, is

$$\sup_{b \in [0, 1],\ c(b) < \infty}\ \sup_{A \ge 0} \Bigl[\tfrac12 \sigma^2 A^2 f''(u) + \bigl(c - c(b) + \mu A\bigr) f'(u) + \lambda\bigl(E[f(u - bY_1)] - f(u)\bigr)\Bigr] = 0, \qquad u > 0.$$

A verification theorem would give $\delta$ and an optimal strategy from a solution of this equation. But a strictly increasing solution that is twice continuously differentiable on $[0, \infty)$ need not satisfy $\delta(u) = f(u)/f(\infty)$, where $f(\infty) = \lim_{x \to \infty} f(x)$, and more than one such solution can have $f(0) = 1$.

**Boundedness.** Any strictly increasing solution as above is bounded. Put $k = \mu^2/(2\sigma^2)$. Finiteness of the supremum gives $f'' \le 0$, hence $f' > 0$ by strict increase and concavity, and then $f'' < 0$ for $u > 0$. Maximising the quadratic in $A$ and choosing $b = 1$ gives $k(f')^2/(-f'') \le \lambda(f(u) - E[f(u - Y_1)])$. If $E[Y_1] < \infty$, integrating to $T$ bounds the integral of the right side by $\lambda E[Y_1] f(T)$, by translation and the zero extension. Cauchy–Schwarz therefore gives $k(f(T) - f(0))^2 \le f'(0) \lambda E[Y_1] f(T)$, which bounds $f(T)$ uniformly. If $E[Y_1] = \infty$, then $c(0) < \infty$; choosing $b = 0$ instead gives $k f' \le (c(0) - c)(-f'')$, and integration again gives a uniform bound. This argument does not identify the survival probability or establish uniqueness.

**The equation at zero surplus.** Every strictly increasing solution as above also satisfies the displayed equation at $u = 0$, with right derivatives. So the equation at $u = 0$ is no further condition: the solution is bounded, and $\delta(u) = f(u)/f(\infty)$ and uniqueness when $f(0) = 1$ can fail, with it as without it (derived here).

**An upper bound.** Of the formula $\delta(u) = f(u)/f(\infty)$, the inequality $\delta(u) \le f(u)/f(\infty)$ holds for every strictly increasing solution as above and every $u \ge 0$.

**Maximizers.** For a strictly increasing solution as above and every $x \ge 0$, the supremum in the equation at $u = x$ is attained, at $A^*(x) = -\mu f'(x)/(\sigma^2 f''(x))$ and at some $b^*(x)$ with $c(b^*(x)) < \infty$ (derived here). The strategy $(A^*(X_{t-}), b^*(X_{t-}))$ need not be optimal.

## Remarks

Without a further condition the equation can have several increasing solutions with $f(0) = 1$, so no verification theorem is stated here.

## Expansion

- Find in the source a verification theorem for this equation and state its hypotheses, among them any condition on $f$ at zero surplus and its regularity there.
- State what it concludes under these hypotheses about $\delta$ and about uniqueness.
- State on a page of its own whether a feedback strategy built from the maximizers in the equation exists, is admissible and is optimal, with its controls at zero surplus and after ruin.

## Depends on

None. The page defines the model in full.

## Proof depends on

No proof of a verification theorem is written here yet.

## Sources

- H. Schmidli, "On minimizing the ruin probability by investment and reinsurance", *Annals of Applied Probability* 12(3):890–907, 2002, <https://doi.org/10.1214/aoap/1031863173>, Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and Theorem 1. The finiteness and integrability of $c(b_t)$, the restriction to $c(b) < \infty$ and to $u > 0$ in the equation and the one-sided derivatives at $0$ are readings made on this page. The proof of boundedness is not taken from the source.

# First-order perturbation of a rational expectations model in the size of the shocks

Let $n_x, n_y, n_\varepsilon \ge 1$ and $n = n_x + n_y$. Let $f$ be a continuously differentiable map from an open set $V \subseteq \mathbb{R}^{n_y} \times \mathbb{R}^{n_y} \times \mathbb{R}^{n_x} \times \mathbb{R}^{n_x}$ to $\mathbb{R}^n$, with arguments written $(y', y, x', x)$, let $\eta$ be a real $n_x \times n_\varepsilon$ matrix, and let $\varepsilon$ be a bounded random vector in $\mathbb{R}^{n_\varepsilon}$ with $E\varepsilon = 0$. Here $x$ is the state, $y$ the vector of the other variables, a prime marks the next period, and the number $\sigma$ scales the shocks.

Let $\bar x \in \mathbb{R}^{n_x}$ and $\bar y \in \mathbb{R}^{n_y}$ with $(\bar y, \bar y, \bar x, \bar x) \in V$. Let $g$ and $h$ be continuously differentiable maps from a neighbourhood of $(\bar x, 0)$ in $\mathbb{R}^{n_x} \times \mathbb{R}$ to $\mathbb{R}^{n_y}$ and $\mathbb{R}^{n_x}$, with

$$g(\bar x, 0) = \bar y, \qquad h(\bar x, 0) = \bar x,$$

such that for all $(x, \sigma)$ close enough to $(\bar x, 0)$

$$E\, f\bigl( g(h(x, \sigma) + \sigma\eta\varepsilon, \sigma),\ g(x, \sigma),\ h(x, \sigma) + \sigma\eta\varepsilon,\ x \bigr) = 0.$$

Write $f_{y'}, f_y, f_{x'}$ for the partial derivatives of $f$ at $(\bar y, \bar y, \bar x, \bar x)$, and $g_x, g_\sigma, h_x, h_\sigma$ for the partial derivatives of $g$ and $h$ at $(\bar x, 0)$. Suppose that the $n \times n$ matrix

$$\bigl( f_{y'}\, g_x + f_{x'} \ \big|\ f_{y'} + f_y \bigr)$$

is invertible. Then

$$h_\sigma = 0 \quad \text{and} \quad g_\sigma = 0.$$

In particular, the first-order Taylor polynomials of $g$ and $h$ at $(\bar x, 0)$ are $\bar y + g_x (x - \bar x)$ and $\bar x + h_x (x - \bar x)$, without a term in $\sigma$.

## Expansion

Put $x = \bar x$ and differentiate the equation in $\sigma$ at $\sigma = 0$. The derivative may be taken under the expectation, because $\varepsilon$ is bounded. By the chain rule the derivative of the integrand is $f_{y'}\bigl(g_x(h_\sigma + \eta\varepsilon) + g_\sigma\bigr) + f_y g_\sigma + f_{x'}(h_\sigma + \eta\varepsilon)$. Since $E\varepsilon = 0$, the terms with $\eta\varepsilon$ have expectation $0$, and what remains is a homogeneous linear system for $(h_\sigma, g_\sigma)$ with the matrix of the statement. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Schmitt-Grohé and Uribe for the first-order coefficients on the scale of the shocks, compare the statement and its assumptions with it and give the place.

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Sources

- S. Schmitt-Grohé and M. Uribe, Solving dynamic general equilibrium models using a second-order approximation to the policy function, *Journal of Economic Dynamics and Control* 28 (2004), 755–775 (not read; unverified).

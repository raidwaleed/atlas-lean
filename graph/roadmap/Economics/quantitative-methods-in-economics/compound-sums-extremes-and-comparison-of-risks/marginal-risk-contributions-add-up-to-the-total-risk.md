# Marginal risk contributions add up to the total risk for a differentiable risk measure that is positively homogeneous of degree one

Let $\mathcal{X}$ be a real vector space of random variables, read as losses, and let $\rho : \mathcal{X} \to \mathbb{R}$ be positively homogeneous of degree one: $\rho(tX) = t \rho(X)$ for every $X \in \mathcal{X}$ and every real $t > 0$. Let $n \ge 1$ and $X_1, \dots, X_n \in \mathcal{X}$, and for $u \in \mathbb{R}^n$ let

$$f(u) = \rho(u_1 X_1 + \dots + u_n X_n)$$

be the risk of the portfolio that holds $u_i$ units of position $i$. If $f$ is differentiable at $u$, then

$$\sum_{i=1}^{n} u_i \frac{\partial f}{\partial u_i}(u) = f(u).$$

So the marginal risk contributions $u_i \, \partial f / \partial u_i(u)$ allocate the whole risk $f(u)$ to the $n$ positions, with no remainder.

## Remarks

[Euler's identity in coordinates](../../../Analysis/real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-fderiv-single.md) states the identity behind this for functions that are homogeneous, of any real degree, on the positive orthant. Here positions of either sign are allowed.

## Expansion

The function $t \mapsto f(tu)$ equals $t f(u)$ for $t > 0$, so its derivative at $t = 1$ is $f(u)$. By the chain rule the same derivative is $\sum_i u_i \, \partial f / \partial u_i(u)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of McNeil, Frey and Embrechts for the Euler principle of capital allocation, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and Tools*, Princeton University Press, 2005 (not read; unverified).
- D. Tasche, "Risk contributions and performance measurement", working paper, Technische Universität München, 1999 (not read; unverified).

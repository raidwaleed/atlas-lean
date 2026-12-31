# Moore–Shannon inequality for the derivative of two-terminal reliability

Let $G$ be a finite undirected graph, in which loops and parallel edges are allowed, and let $s$ and $t$ be vertices of $G$, possibly equal. For $0 \le p \le 1$ let every edge work with probability $p$, independently of the other edges, and let $h(p)$ be the [two-terminal reliability](two-terminal-reliability-deletion-contraction.md): the probability that some path from $s$ to $t$ has only working edges, where the path without edges counts when $s = t$. Then $h$ is differentiable for $0 < p < 1$, and

$$h'(p) \ge \frac{h(p) \, (1 - h(p))}{p \, (1 - p)} \qquad \text{for } 0 < p < 1.$$

The numerator is the variance of the indicator of the event that $s$ and $t$ are joined by working edges, and the denominator is the variance of a random variable that is $1$ with probability $p$ and $0$ otherwise.

## Expansion

The function $h$ is a polynomial in $p$: it is the sum of $p^{|A|} (1 - p)^{m - |A|}$ over the sets $A$ of edges that contain a path from $s$ to $t$, where $m$ is the number of edges. Let $f$ be the indicator of the connection event and $M$ the number of working edges. Russo's formula in covariance form says that $p(1 - p)\, h'(p)$ is the covariance of $f$ and $M$. Repairing one edge raises $M$ by one and $f$ by at most one, so $f$ and $M - f$ are both nondecreasing functions of the edge states. By the FKG inequality for the product measure their covariance is nonnegative, so the covariance of $f$ and $M$ is at least the variance of $f$, which is $h(p)(1 - h(p))$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Moore and Shannon for the differential inequality for the probability that a relay network is closed, compare the statement with it and give the place.

## Depends on

- [Two-terminal reliability and its deletion–contraction recursion for independent edge failures](two-terminal-reliability-deletion-contraction.md)

## Proof depends on

- [Russo's formula, covariance form, for an arbitrary event](../../../Probability/correlation-inequalities/harris-fkg-bk/russo-s-formula-and-pivotal-coordinates/has-deriv-at-prob-eq-sum-cov.md)
- [FKG inequality](../../../Probability/correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)

## Sources

- E. F. Moore and C. E. Shannon, "Reliable circuits using less reliable relays", *Journal of the Franklin Institute* 262 (1956), 191–208 and 281–297 (not read; unverified).

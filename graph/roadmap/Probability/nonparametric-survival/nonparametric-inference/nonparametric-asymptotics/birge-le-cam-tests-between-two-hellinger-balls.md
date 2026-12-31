# Birgé–Le Cam tests between two Hellinger balls

Let $P_0$ and $P_1$ be two different probability measures on a measurable space $(\mathcal X, \mathcal A)$. Write $h$ for the [Hellinger distance](../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md) with the normalisation

$$
h^2(P, Q) = 1 - \int \sqrt{p\,q}\; d\mu ,
$$

where $p$ and $q$ are densities of the probability measures $P$ and $Q$ with respect to a $\sigma$-finite measure $\mu$ that dominates both, so that $0 \le h \le 1$. Let $0 < \lambda < 1/2$.

There is a measurable function $\varphi : \mathcal X \to (0, \infty)$ such that the following holds for every $n \ge 1$, all probability measures $Q_1, \dots, Q_n$ on $(\mathcal X, \mathcal A)$ and all independent random variables $X_1, \dots, X_n$ with values in $\mathcal X$ for which $X_i$ has the law $Q_i$.

- If $h(Q_i, P_0) \le \lambda\, h(P_0, P_1)$ for every $i \le n$, then

$$
\mathbb P\Bigl(\prod_{i=1}^n \varphi(X_i) \ge 1\Bigr) \le \exp\bigl(-n\,(1 - 2\lambda)^2\, h^2(P_0, P_1)\bigr) .
$$

- If $h(Q_i, P_1) \le \lambda\, h(P_0, P_1)$ for every $i \le n$, then

$$
\mathbb P\Bigl(\prod_{i=1}^n \varphi(X_i) < 1\Bigr) \le \exp\bigl(-n\,(1 - 2\lambda)^2\, h^2(P_0, P_1)\bigr) .
$$

So let the test decide for the ball of radius $\lambda\, h(P_0, P_1)$ around $P_1$ when the product is at least $1$, and for the ball of the same radius around $P_0$ otherwise. If the laws $Q_1, \dots, Q_n$ all lie in one of the two balls, the test decides for the other ball with probability at most the common right-hand side of the two bounds.

## Remarks

See [Robust Le Cam-Birgé test with clipped likelihood-ratio weights](../../../statistical-estimation/minimax-lower-bounds/robust-hypothesis-selection/le-cam-birge-pairwise-test.md) for a test with clipped likelihood-ratio weights, for independent identically distributed observations with values in a finite set.

## Expansion

Put $\nu = P_0 + P_1$, choose densities of $P_0$ and $P_1$ with respect to $\nu$ with values in $[0, \infty)$, and let $u$ and $v$ be their square roots. Let $\omega \in (0, \pi/2]$ be the angle with $\cos\omega = \int u v\, d\nu$; it is not $0$, because $P_0 \ne P_1$. Then $h^2(P_0, P_1) = 1 - \cos\omega = 2\sin^2(\omega/2)$. Put $A = \sin((1 - \lambda)\omega)$ and $B = \sin(\lambda\omega)$, so that $0 < B < A$, and

$$
w_0 = \frac{A u + B v}{\sin\omega}, \qquad w_1 = \frac{B u + A v}{\sin\omega} .
$$

In the plane spanned by the unit vectors $u$ and $v$ of $L^2(\nu)$, $w_0$ is the unit vector between $u$ and $v$ at angle $\lambda\omega$ from $u$, and $w_1$ is the one at angle $\lambda\omega$ from $v$. So $\int w_0^2\, d\nu = \int w_1^2\, d\nu = 1$, $\int u\, w_0\, d\nu = \cos(\lambda\omega)$ and $\int w_0 w_1\, d\nu = \cos((1 - 2\lambda)\omega)$. Let $\varphi = w_1/w_0$ where $u + v > 0$, and $\varphi = 1$ where $u = v = 0$. With $M = A/B > 1$, the inequalities $1/M \le \varphi \le M$ hold everywhere.

Let $Q$ be a probability measure with $h(Q, P_0) \le \lambda\, h(P_0, P_1)$. Replace $\nu$ by $\mu = Q + P_0 + P_1$, which multiplies $u$, $v$, $w_0$ and $w_1$ by one common function and keeps the integrals above and the identity $\varphi\, w_0 = w_1$, and let $t$ be the square root of the density of $Q$ with respect to $\mu$. From $t^2 = (t - w_0)^2 + 2 t w_0 - w_0^2$ and $\varphi \le M$,

$$
\int \varphi\, dQ \le M \int (t - w_0)^2\, d\mu + 2\int t\, w_1\, d\mu - \int w_0 w_1\, d\mu
= 2M - 2\int t\,(M w_0 - w_1)\, d\mu - \cos((1 - 2\lambda)\omega) .
$$

The identity $\sin^2 a - \sin^2 b = \sin(a + b)\sin(a - b)$ gives $M w_0 - w_1 = K u$ with $K = \sin((1 - 2\lambda)\omega)/\sin(\lambda\omega) > 0$. Multiply this by $w_0$ and integrate: $K\cos(\lambda\omega) = M - \cos((1 - 2\lambda)\omega)$. The function $s \mapsto \sin s$ is concave on $[0, \pi/2]$ and vanishes at $0$, so $\sin(\lambda\omega/2) \ge \lambda\sin(\omega/2)$ and

$$
\int t\, u\, d\mu = 1 - h^2(Q, P_0) \ge 1 - 2\lambda^2\sin^2(\omega/2) \ge 1 - 2\sin^2(\lambda\omega/2) = \cos(\lambda\omega) .
$$

Hence $\int \varphi\, dQ \le 2M - 2K\cos(\lambda\omega) - \cos((1 - 2\lambda)\omega) = \cos((1 - 2\lambda)\omega)$. By the same concavity,

$$
\cos((1 - 2\lambda)\omega) = 1 - 2\sin^2\bigl((1 - 2\lambda)\omega/2\bigr) \le 1 - (1 - 2\lambda)^2 h^2(P_0, P_1) \le \exp\bigl(-(1 - 2\lambda)^2 h^2(P_0, P_1)\bigr) .
$$

Independence and Markov's inequality for $\prod_i \varphi(X_i)$ give the first bound. Exchanging $P_0$ and $P_1$ replaces $\varphi$ by $1/\varphi$, and Markov's inequality for $\prod_i 1/\varphi(X_i)$ gives the second. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Birgé's article for the tests between two Hellinger balls, compare the statement and its constant with it and give the place.

## Depends on

- [Hellinger distance](../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Proof depends on

- [Hellinger distance through densities against any dominating measure](../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist-with-density.md)

## Sources

- Lucien Birgé, "Approximation dans les espaces métriques et théorie de l'estimation", *Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete* 65, 1983 (not read; unverified).
- Lucien Le Cam, "Convergence of Estimates Under Dimensionality Restrictions", *The Annals of Statistics* 1(1), 1973 (not read; unverified).

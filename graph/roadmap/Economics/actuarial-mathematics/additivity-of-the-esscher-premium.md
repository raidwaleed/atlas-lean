# Additivity of the Esscher premium for independent risks

Let $h$ be a real number. For a real random variable $X$ whose moment generating function $r \mapsto E[e^{rX}]$ is finite on an open interval that contains $h$, the *Esscher premium* of $X$ with parameter $h$ is

$$
\pi_h(X) = \frac{E[X e^{hX}]}{E[e^{hX}]}.
$$

It is a well-defined real number, because $E[|X| e^{hX}] < \infty$ and $0 < E[e^{hX}] < \infty$.

Let $n \ge 1$, and let $X_1, \dots, X_n$ be independent real random variables such that the moment generating function of each $X_i$ is finite on an open interval that contains $h$. Then the moment generating function of $X_1 + \cdots + X_n$ is finite on an open interval that contains $h$, and

$$
\pi_h(X_1 + \cdots + X_n) = \pi_h(X_1) + \cdots + \pi_h(X_n).
$$

## Expansion

For small $\delta > 0$ all the generating functions are finite at $h \pm \delta$, and $\delta |x| e^{hx} \le e^{(h+\delta)x} + e^{(h-\delta)x}$ gives the integrability. By independence, the expectation of $e^{h(X_1 + \cdots + X_n)}$ is the product of the numbers $E[e^{hX_j}]$. In the same way, the expectation of $X_i e^{h(X_1 + \cdots + X_n)}$ is $E[X_i e^{hX_i}]$ times the product of the numbers $E[e^{hX_j}]$ with $j \ne i$. Its quotient by the first expectation is $\pi_h(X_i)$, and the sum over $i$ gives the result. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Goovaerts, De Vylder and Haezendonck for the additivity of the Esscher premium for independent risks, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. Goovaerts, F. De Vylder, J. Haezendonck, *Insurance Premiums: Theory and Applications*, North-Holland, 1984 (not read; unverified).
- H. Bühlmann, "An economic premium principle", *ASTIN Bulletin* 11 (1980), 52–60 (not read; unverified).

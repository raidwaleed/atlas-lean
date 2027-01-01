# Dual mixed volumes of star bodies

Let $n \ge 2$, let $S^{n-1}$ be the unit sphere of $\mathbb{R}^n$, and let $\sigma$ be its surface measure. For a continuous function $\rho : S^{n-1} \to (0, \infty)$ let

$$
K_\rho = \{t u : u \in S^{n-1},\ 0 \le t \le \rho(u)\}.
$$

A *star body* is a set of this form. The function $\rho$ is determined by $K = K_\rho$, and it is called the *radial function* $\rho_K$ of $K$. The *dual mixed volume* of star bodies $K_1, \dots, K_n$ in $\mathbb{R}^n$ is

$$
\tilde V(K_1, \dots, K_n) = \frac{1}{n} \int_{S^{n-1}} \rho_{K_1}(u) \cdots \rho_{K_n}(u) \, d\sigma(u).
$$

Let $|K|$ be the volume of $K$, that is, its Lebesgue measure. Then $\tilde V(K, \dots, K) = |K|$ for every star body $K$, and for all star bodies $K_1, \dots, K_n$

$$
\tilde V(K_1, \dots, K_n)^n \le |K_1| \cdots |K_n|.
$$

Equality holds if and only if $K_1, \dots, K_n$ are dilates of each other, that is, for every $i$ there is a real number $c_i > 0$ with $K_i = c_i K_1$.

## Expansion

In polar coordinates the volume of $K$ is the integral over $S^{n-1}$ of $\int_0^{\rho_K(u)} t^{n-1} \, dt = \rho_K(u)^n / n$, which gives the first formula. The inequality is Hölder's inequality for the product of the $n$ functions $\rho_{K_1}, \dots, \rho_{K_n}$ with all exponents equal to $n$. In this case equality holds exactly if the functions $\rho_{K_i}^n$ are proportional to each other almost everywhere. As they are continuous and positive, this means that $\rho_{K_i} = c_i \rho_{K_1}$ with constants $c_i > 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lutwak for dual mixed volumes and their inequality, compare the statement, the class of star bodies and the normalisation with it and give the place.

## Depends on

- [The kernel of a star-shaped set](kernel-of-a-star-shaped-set.md), for star-shaped sets

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for two functions, from which the one for $n$ functions follows by induction

## Related topics

- [Minkowski mixed volumes and Steiner's formula](../convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/minkowski-mixed-volumes-and-steiner-formula.md)

## Sources

- E. Lutwak, *Dual mixed volumes*, Pacific Journal of Mathematics 58 (1975), 531–538 (not read; unverified).

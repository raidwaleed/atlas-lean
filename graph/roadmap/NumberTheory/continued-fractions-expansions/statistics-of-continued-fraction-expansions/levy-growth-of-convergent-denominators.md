# Lévy's theorem on the denominators of the convergents of almost every real number

For an irrational real number $x$ let $x = [a_0(x); a_1(x), a_2(x), \dots]$ be its regular continued fraction, and let $q_n(x)$ be the denominator of its $n$-th convergent $[a_0(x); a_1(x), \dots, a_n(x)]$ in lowest terms. So $q_0 = 1$, $q_1 = a_1$ and $q_{n+2} = a_{n+2} q_{n+1} + q_n$ for $n \ge 0$. Then for almost every real $x$, with respect to Lebesgue measure,

$$
\lim_{n \to \infty} \frac{\log q_n(x)}{n} = \frac{\pi^2}{12 \log 2} ,
$$

where $\log$ is the natural logarithm. The rational numbers, whose continued fraction is finite, form a null set and are left out.

## Expansion

It is enough to take an irrational $x$ in $(0, 1)$. Let $G$ be the Gauss map, and write $p_m(y)/q_m(y)$ for the convergents of $y \in (0, 1)$. Since $p_m(y) = q_{m-1}(G y)$, the number $1/q_n(x)$ is the product of the convergents $p_{n-k}(G^k x)/q_{n-k}(G^k x)$ for $0 \le k < n$. The difference of such a convergent and $G^k x$, divided by the convergent, is in absolute value at most $1/q_{n-k+1}(G^k x)$, which is at most the reciprocal of a Fibonacci number, so $\log q_n(x)$ differs from $-\sum_{k < n} \log G^k x$ by a bounded amount. Birkhoff's theorem for the ergodic Gauss map gives the limit of the averages of $-\log G^k x$, and the integral of $-\log$ for the Gauss probability is $\pi^2/(12 \log 2)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Iosifescu and Kraaikamp for Lévy's theorem on the denominators of the convergents, compare the statement with it and give the place.

## Depends on

- [Convergent denominators as continuants](../part-01/continued-fractions-of-quadratic-irrationals/convergent-den.md)
- [Fundamental interval of a string](../part-01/gauss-kuzmin-masses-of-continued-fraction-string/cf-cylinder.md), for the digits of the continued fraction

## Proof depends on

- [Convergent matrix](../part-01/gauss-kuzmin-masses-of-continued-fraction-string/convergent-matrix.md), for the numerators and denominators of the convergents
- [The Gauss map preserves the Gauss probability](../../../Dynamics/low-dimensional-dynamics/ordinary-gauss-map/gauss-measure-invariance.md)
- [Correlations and the absolutely continuous Gauss law](../../../Dynamics/low-dimensional-dynamics/ordinary-gauss-map/gauss-correlations.md), for strong mixing
- [Mixing implies ergodicity](../../../Dynamics/ergodic-theory/mixing/ergodic.md)
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)

## Sources

- P. Lévy, "Sur le développement en fraction continue d'un nombre choisi au hasard", *Compositio Mathematica* 3 (1936), 286–303 (not read; unverified).
- M. Iosifescu and C. Kraaikamp, *Metrical Theory of Continued Fractions*, Kluwer Academic Publishers, 2002 (not read; unverified).

# Khinchin's theorem on the geometric mean of partial quotients

For an irrational real number $x$ let $x = [a_0(x); a_1(x), a_2(x), \dots]$ be its regular continued fraction, so that $a_0(x)$ is an integer and $a_1(x), a_2(x), \dots$ are positive integers. Then for almost every real $x$, with respect to Lebesgue measure,

$$
\lim_{n \to \infty} \bigl( a_1(x)\, a_2(x) \cdots a_n(x) \bigr)^{1/n}
= \prod_{r=1}^{\infty} \Bigl( 1 + \frac{1}{r(r+2)} \Bigr)^{\log r / \log 2} ,
$$

where $\log$ is the natural logarithm and the infinite product converges to a finite positive number. The rational numbers, whose continued fraction is finite, form a null set and are left out.

## Expansion

The digits $a_i(x)$ with $i \ge 1$ do not change when an integer is added to $x$, so it is enough to take $x$ in $(0, 1)$. There $a_{i+1}(x) = a_1(G^i x)$ for the Gauss map $G$. The function $\log a_1$ is integrable for the Gauss probability, because the probability of $a_1 = r$ is $\log_2 (1 + 1/(r(r+2)))$. Since the Gauss map is ergodic for this probability, Birkhoff's theorem gives the limit of the averages of $\log a_1, \dots, \log a_n$ almost everywhere, and the exponential of the limit is the product above. The Gauss probability and Lebesgue measure on $(0, 1)$ have the same null sets. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Khinchin's book for the theorem on the geometric mean of the partial quotients, compare the statement with it and give the place.

## Depends on

- [Fundamental interval of a string](../part-01/gauss-kuzmin-masses-of-continued-fraction-string/cf-cylinder.md), for the digits of the continued fraction

## Proof depends on

- [The Gauss map preserves the Gauss probability](../../../Dynamics/low-dimensional-dynamics/ordinary-gauss-map/gauss-measure-invariance.md)
- [Correlations and the absolutely continuous Gauss law](../../../Dynamics/low-dimensional-dynamics/ordinary-gauss-map/gauss-correlations.md), for strong mixing
- [Mixing implies ergodicity](../../../Dynamics/ergodic-theory/mixing/ergodic.md)
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)

## Sources

- A. Ya. Khinchin, *Continued Fractions*, University of Chicago Press, 1964 (not read; unverified).
- A. Khintchine, "Metrische Kettenbruchprobleme", *Compositio Mathematica* 1 (1935), 361–382 (not read; unverified).

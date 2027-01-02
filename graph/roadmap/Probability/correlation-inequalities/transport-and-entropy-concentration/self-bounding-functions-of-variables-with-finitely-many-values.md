# Variance and tail bounds for self-bounding functions of variables with finitely many values

Let $\mathcal X$ be a finite nonempty set, and let $X_1, \dots, X_n$ be independent random variables with values in $\mathcal X$, not necessarily identically distributed. Let $f : \mathcal X^n \to \mathbb R$ be [self-bounding](self-bounding-functions-on-a-power-of-a-finite-set.md), and let $Z = f(X_1, \dots, X_n)$. Then

$$
\operatorname{Var} Z \le E Z .
$$

If $E Z > 0$, then for every $t \ge 0$

$$
P(Z \ge E Z + t) \le \exp\Bigl(-\frac{t^2}{2 E Z + 2t/3}\Bigr), \qquad P(Z \le E Z - t) \le \exp\Bigl(-\frac{t^2}{2 E Z}\Bigr) .
$$

See [Concentration of self-bounding functions](concentration-of-self-bounding-functions.md).

## Sources

- S. Boucheron, G. Lugosi and P. Massart, A sharp concentration inequality with applications, Random Structures and Algorithms 16(3) (2000), 277-292, main theorem, <https://doi.org/10.1002/(SICI)1098-2418(200005)16:3%3C277::AID-RSA4%3E3.0.CO;2-1>

# Self-bounding functions on a power of a finite set

Let $\mathcal X$ be a finite nonempty set, let $n \ge 1$, and let $f : \mathcal X^n \to \mathbb R$. For $x \in \mathcal X^n$ and $1 \le i \le n$ let

$$
f_i(x) = \min_{a \in \mathcal X} f(x_1, \dots, x_{i-1}, a, x_{i+1}, \dots, x_n) .
$$

The function $f$ is **self-bounding** if for every $x \in \mathcal X^n$

$$
f(x) - f_i(x) \le 1 \quad \text{for every } i, \qquad \sum_{i=1}^n \bigl(f(x) - f_i(x)\bigr) \le f(x) .
$$

In particular, $f \ge 0$, since $f_i \le f$ for every $i$.

See [Variance and tail bounds for self-bounding functions of variables with finitely many values](self-bounding-functions-of-variables-with-finitely-many-values.md) and [Concentration of self-bounding functions](concentration-of-self-bounding-functions.md).

## Sources

- S. Boucheron, G. Lugosi and P. Massart, A sharp concentration inequality with applications, Random Structures and Algorithms 16(3) (2000), 277-292, main theorem, <https://doi.org/10.1002/(SICI)1098-2418(200005)16:3%3C277::AID-RSA4%3E3.0.CO;2-1>

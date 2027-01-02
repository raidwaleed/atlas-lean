# The Hartmann–Tzeng bound for cyclic codes

Let $\mathbb{F}_q$ be a finite field, and let $n \ge 1$ be an integer that is coprime to $q$. Let $\alpha$ be an element of order $n$ in the multiplicative group of an extension field of $\mathbb{F}_q$; such an element exists because $n$ and $q$ are coprime. Let $C \subseteq \mathbb{F}_q^n$ be a [cyclic code](generator-and-check-polynomials.md), and write a word $(c_0, \dots, c_{n-1})$ as the polynomial $c(x) = c_0 + c_1 x + \dots + c_{n-1} x^{n-1}$.

Let $b$, $u$, $v$, $\delta \ge 2$ and $s \ge 0$ be integers with $\gcd(n, u) = 1$ and $\gcd(n, v) < \delta$, such that

$$c(\alpha^{b + i u + j v}) = 0 \qquad \text{for every } c \in C, \ 0 \le i \le \delta - 2 \text{ and } 0 \le j \le s.$$

Then every word in $C$ other than $0$ has at least $\delta + s$ coordinates that are not $0$. So, if $C \ne \{0\}$, the [minimum distance](../../linear-codes/min-dist.md) of $C$ is at least $\delta + s$.

## Expansion

Let $c \in C$ have $w$ coordinates that are not $0$, at the places in a set $J$ with $1 \le w \le \delta + s - 1$ elements. For $k \in J$ put $y_k = \alpha^{uk}$ and $z_k = \alpha^{vk}$. The conditions give $\sum_{k \in J} c_k \alpha^{bk} f(y_k) g(z_k) = 0$ for all polynomials $f$ of degree at most $\delta - 2$ and $g$ of degree at most $s$ over the extension field that contains $\alpha$. Fix $k_0 \in J$. The elements $y_k$ are different, as $\gcd(n, u) = 1$, and at most $\gcd(n, v) - 1 \le \delta - 2$ elements $k \ne k_0$ of $J$ have $z_k = z_{k_0}$. Choose $f$ with $f(y_{k_0}) \ne 0$ that vanishes at $y_k$ for these $k$ and, as far as the degree allows, for further $k \ne k_0$ in $J$. At most $s$ elements of $J$ other than $k_0$ are then left, and some $g$ of degree at most $s$ vanishes at $z_k$ for them, but not at $z_{k_0}$. Only the term for $k_0$ remains in the sum, and it is not $0$. This is a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hartmann and Tzeng for the generalisations of the BCH bound, compare the statement with it, in particular the conditions on the two steps $u$ and $v$, and give the place.

## Depends on

- [Generator and check polynomials of cyclic codes](generator-and-check-polynomials.md)
- [Minimum distance](../../linear-codes/min-dist.md)

## Proof depends on

- [Minimum distance equals minimum weight](../../linear-codes/min-dist-eq-min-weight.md)

## Related topics

- [The BCH bound for cyclic codes](bch-bound.md)

## Sources

- C. R. P. Hartmann and K. K. Tzeng, "Generalizations of the BCH bound", *Information and Control* 20 (1972), 489–498 (not read; unverified).

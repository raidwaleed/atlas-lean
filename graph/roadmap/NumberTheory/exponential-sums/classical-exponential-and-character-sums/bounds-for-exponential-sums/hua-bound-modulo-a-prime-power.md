# Hua's bound for complete exponential sums modulo a prime power

Let $k \ge 2$ and $l \ge 1$ be integers and let $p$ be a prime number. Let $f(x) = a_k x^k + \dots + a_1 x + a_0$ be a polynomial with integer coefficients such that $p$ does not divide all of $a_1, \dots, a_k$. The leading coefficient $a_k$ may be zero or divisible by $p$. Then

$$
\Bigl| \sum_{x=0}^{p^l - 1} e^{2\pi i f(x)/p^l} \Bigr| \le k^3\, p^{\,l(1 - 1/k)} .
$$

## Expansion

For $l = 1$ and $p \le k$ the bound is trivial. For $l = 1$ and $p > k$ the sum is $0$ if the degree of $f$ modulo $p$ is $1$, and otherwise the bound follows from Mordell's argument: the mean of the $2k$-th power of the absolute value of the sum, over all polynomials modulo $p$ of degree at most $k$ without constant term, is controlled by a count of solutions of equations between power sums, and the substitutions $x \mapsto ux + v$ give many polynomials whose sums have the same absolute value. For $l \ge 2$ let $p^t$ be the largest power of $p$ that divides all coefficients of $f'$, so that $p^t \le k$. If $l \le 2t + 1$ the bound is trivial. If $l \ge 2t + 2$, only the residue classes modulo $p$ of the zeros of $p^{-t} f'$ modulo $p$ contribute. On such a class, with $x = \mu + py$, the polynomial $f(\mu + py) - f(\mu)$ is a power $p^\sigma$, with $1 \le \sigma \le k$, times a polynomial of the same kind. If $\sigma < l$, the sum over the class reduces to one modulo $p^{l - \sigma}$. If $\sigma \ge l$, all terms of the class are equal, and their sum has the absolute value $p^{l-1} \le p^{l(1 - 1/k)}$, because $l \le \sigma \le k$. The induction on $l$ keeps the factor $\max(1, N)$, where $N$ is the number of zeros of $p^{-t} f'$ modulo $p$, counted with multiplicity, and where the same number is formed for each new polynomial with its own derivative and its own $t$. The new polynomial that belongs to $\mu$ has at most as many zeros in this sense as the multiplicity of $\mu$, which is at least $1$, so this factor does not grow. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hua's book for the bound of a complete exponential sum of a polynomial modulo a prime power, compare the statement and the factor $k^3$ with it and give the place.

## Depends on

None.

## Proof depends on

- [Roots-of-unity filter](../../roots-filter.md), for the sum of the values of an additive character

## Sources

- L. K. Hua, *Additive Theory of Prime Numbers*, Translations of Mathematical Monographs 13, American Mathematical Society, 1965 (not read; unverified).
- R. C. Vaughan, *The Hardy–Littlewood Method*, second edition, Cambridge University Press, 1997 (not read; unverified).

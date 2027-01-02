# The infinitude of irregular primes

An odd prime number $p$ is **irregular** if there is an even integer $k$ with $2 \le k \le p - 3$ such that $p$ divides the numerator, in lowest terms, of the $k$-th Bernoulli number $B_k$. There are infinitely many irregular primes.

## Expansion

Let $p_1, \dots, p_s$ be irregular primes, where $s$ may be $0$. Let $n$ be a positive multiple of $2 (p_1 - 1) \cdots (p_s - 1)$ that is so large that $|B_n / n| > 1$; there is one, because $|B_n / n| = 2 (n - 1)! \, \zeta(n) / (2 \pi)^n$ for even $n \ge 2$. Let $p$ be a prime that divides the numerator of $B_n / n$ in lowest terms. By the von Staudt–Clausen theorem $p - 1$ does not divide $n$, so $p$ is none of $2, 3, p_1, \dots, p_s$. Let $k$ be the remainder of $n$ on division by $p - 1$. Then $k$ is even and $2 \le k \le p - 3$, and Kummer's congruence shows that $p$ divides the numerator of $B_k / k$, and so that of $B_k$. So $p$ is another irregular prime. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Ireland and Rosen for the theorem that there are infinitely many irregular primes, compare the statement and the definition of an irregular prime with it and give the place.

## Depends on

None.

## Proof depends on

- [Even zeta values and Bernoulli numbers](../../zeta-l-functions/riemann-zeta/zeta-even-integers-bernoulli.md)
- [Kummer's congruence](kummer-congruence.md)
- [Von Staudt–Clausen theorem](identities-for-bernoulli-numbers/von-staudt-clausen.md)

## Related topics

- [The numerator of the thirty-second Bernoulli number is the unique one divisible by 37](bernoulli-thirty-seven-unique-even-index.md)
- [Growth of the even Bernoulli numbers](bernoulli-sign-growth/tendsto-abs-bernoulli-even.md)

## Sources

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, 1990 (not read; unverified).
- L. Carlitz, "Note on irregular primes", *Proceedings of the American Mathematical Society* 5 (1954), 329–331 (not read; unverified).

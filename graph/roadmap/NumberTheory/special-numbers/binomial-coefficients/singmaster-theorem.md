# Singmaster's theorem on the divisibility of almost all binomial coefficients

Let $d \ge 1$ be an integer. For an integer $N \ge 1$ let $A_d(N)$ be the number of pairs $(n, k)$ of integers with $0 \le k \le n < N$ for which $\binom{n}{k}$ is divisible by $d$. The number of all pairs $(n, k)$ of integers with $0 \le k \le n < N$ is $N(N+1)/2$. Then

$$\lim_{N \to \infty} \frac{A_d(N)}{N(N+1)/2} = 1.$$

## Expansion

If $d$ does not divide a binomial coefficient, then some prime power $p^e$ that divides $d$ exactly does not divide it. So it is enough to treat $d = p^e$ with a prime $p$ and $e \ge 1$. Let $p^{m-1} \le N < p^m$ with $m \ge 1$, and write $n = k + l$. The digits of $k$ and $l$ in base $p$ form a sequence of $m$ pairs of digits. By Kummer's theorem $\binom{n}{k}$ is divisible by $p^e$ if at least $e$ of these pairs of digits have a sum of at least $p$, because each of them gives a carry. Among the $p^2$ possible pairs of digits, $p(p-1)/2$ have a sum of at least $p$. So, by the law of large numbers, the proportion of the sequences of $m$ pairs of digits in which fewer than $e$ pairs have a sum of at least $p$ tends to $0$ as $m$ tends to infinity. The number $p^{2m}$ of all sequences is at most $2p^2$ times the number $N(N+1)/2$. So the proportion of the pairs $(n, k)$ for which $p^e$ does not divide $\binom{n}{k}$ tends to $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Singmaster's article for the theorem that any integer divides almost all binomial coefficients, compare the statement, in particular the way in which the proportion is taken, with it and give the place.

## Depends on

None.

## Proof depends on

- [Kummer's theorem for multinomial coefficients](../../../Algebra/polynomials/deep-power-sum-congruences/padic-val-nat-multinomial-eq-sum-carries.md)

## Related topics

- [Fine's count of the entries in a row of Pascal's triangle that are prime to a given prime](fine-digit-product-formula.md)

## Sources

- David Singmaster, *Notes on binomial coefficients III: Any integer divides almost all binomial coefficients*, Journal of the London Mathematical Society (2) 8 (1974), 555–560 (not read; unverified).

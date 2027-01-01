# Fine's count of the entries in a row of Pascal's triangle that are prime to a given prime

Let $p$ be a prime number, let $n \ge 0$ be an integer, and let

$$n = \sum_{i=0}^{a-1} n_i p^i, \qquad 0 \le n_i \le p - 1,$$

be an expansion of $n$ in base $p$ with $a \ge 0$ digits, where leading digits $0$ are allowed and $a = 0$ is possible only for $n = 0$. Then the number of integers $k$ with $0 \le k \le n$ for which $\binom{n}{k}$ is not divisible by $p$ is equal to

$$\prod_{i=0}^{a-1} (n_i + 1),$$

where the empty product is $1$.

## Expansion

Let $0 \le k \le n$, and let $k_i$ with $0 \le i \le a - 1$ be the digits of $k$ in base $p$. By Lucas's theorem $\binom{n}{k}$ is congruent modulo $p$ to the product of the numbers $\binom{n_i}{k_i}$. The number $\binom{n_i}{k_i}$ is $0$ if $k_i > n_i$, and it is not divisible by $p$ if $k_i \le n_i$, because $n_i < p$. So $\binom{n}{k}$ is not divisible by $p$ if and only if $k_i \le n_i$ for all $i$. There are $n_i + 1$ possible values for each digit $k_i$, and every choice of such digits gives an integer $k$ with $0 \le k \le n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fine's article for the number of binomial coefficients in a row that are not divisible by a prime, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [A digit product for a binomial coefficient modulo a prime](lucas-s-theorem-for-binomial-coefficients/a-digit-product-for-a-binomial-coefficient-modul.md)

## Related topics

- [Glaisher's count of odd entries in a row of Pascal's triangle](../../not-yet-classified/card-odd-choose.md)

## Sources

- N. J. Fine, *Binomial coefficients modulo a prime*, The American Mathematical Monthly 54 (1947), 589–592 (not read; unverified).

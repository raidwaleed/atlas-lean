# Delsarte's linear programming bound

Let $n$ and $d$ be natural numbers, zero included. Let $A(n, d)$ be the [greatest size](../asymptotic-bounds-and-linear-code-existence/is-greatest-code-number.md) of a binary code of length $n$ in which any two distinct words are at Hamming distance at least $d$. For $0 \le k \le n$, let $K_k$ be the [binary Krawtchouk polynomial](binary-krawtchouk-polynomials.md) of degree $k$ for words of length $n$.

**The linear program.** Consider all real numbers $a_0, a_1, \dots, a_n \ge 0$ with $a_0 = 1$, with $a_i = 0$ for $0 < i < d$, and with

$$
\sum_{i=0}^{n} a_i K_k(i) \ge 0 \qquad (0 \le k \le n).
$$

Among them the sum $\sum_{i=0}^{n} a_i$ has a maximum, written $\mathrm{LP}(n, d)$, and

$$
A(n, d) \le \mathrm{LP}(n, d).
$$

**The dual form.** Let $f_0, f_1, \dots, f_n$ be real numbers with $f_0 > 0$ and $f_k \ge 0$ for $1 \le k \le n$, and put $f(i) = \sum_{k=0}^{n} f_k K_k(i)$. If $f(i) \le 0$ for every integer $i$ with $d \le i \le n$, then

$$
A(n, d) \le \frac{f(0)}{f_0}.
$$

## Remarks

Since $K_k(0) = \binom{n}{k}$, the program can be written without $a_0, \dots, a_{d-1}$ when $1 \le d \le n$: maximize $1 + \sum_{i=d}^{n} a_i$ over real $a_d, \dots, a_n \ge 0$ with $\binom{n}{k} + \sum_{i=d}^{n} a_i K_k(i) \ge 0$ for $0 \le k \le n$. This is not part of the formal statement.

For $d > n$ the condition on $f$ is empty. For $d = 0$ no coefficients satisfy it, because $f(0) = \sum_{k=0}^{n} f_k \binom{n}{k} \ge f_0 > 0$. This is not part of the formal statement.

## Proof sketch

Let $C$ be a code of size $A(n, d)$ in which distinct words are at distance at least $d$. It is not empty, since a single word is such a code. Let $a_i$ be its [distance distribution](distance-distribution-of-a-binary-code.md): the number of ordered pairs of words of $C$ at distance $i$, divided by $|C|$. Then $a_i \ge 0$, $a_0 = 1$, $a_i = 0$ for $0 < i < d$, and the remaining constraints are the [Delsarte inequalities](delsarte-inequalities.md). So the $a_i$ are feasible, and $\sum_{i} a_i = |C| = A(n, d)$.

For the maximum, note that $K_0 = 1$ and that $\sum_{k=0}^{n} K_k(i)$ is $2^n$ for $i = 0$ and $0$ for $1 \le i \le n$: by the [values as character sums](eval-binary-krawtchouk-eq-sum.md) it is the sum of $(-1)^{x \cdot y}$ over all binary words $y$ of length $n$, for a word $x$ of weight $i$. Every feasible $a$ therefore satisfies

$$
\sum_{i} a_i = \sum_{i} a_i K_0(i) \le \sum_{k} \sum_{i} a_i K_k(i) = 2^n a_0 = 2^n .
$$

The inequality holds because the terms with $k \ge 1$ are nonnegative. The feasible set is closed, bounded and not empty, so the sum attains its maximum on it.

For the dual form, let $a$ be feasible. Then

$$
f_0 \sum_{i} a_i = f_0 \sum_{i} a_i K_0(i) \le \sum_{k} f_k \sum_{i} a_i K_k(i) = \sum_{i} a_i f(i) \le f(0).
$$

The first inequality holds because the terms with $k \ge 1$ are nonnegative, as $f_k \ge 0$ and $\sum_i a_i K_k(i) \ge 0$. The last one holds because $a_0 = 1$ and because, for $i \ge 1$, either $i < d$ and $a_i = 0$, or $i \ge d$ and $a_i f(i) \le 0$. The distance distribution of $C$ gives $f_0 A(n, d) \le f(0)$.

## Sources

- Philippe Delsarte, "An algebraic approach to the association schemes of coding theory", Philips Research Reports Supplements 10 (1973) (historical attribution).
- R. J. McEliece, E. R. Rodemich, H. Rumsey and L. R. Welch, [*New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities*](https://doi.org/10.1109/TIT.1977.1055688), IEEE Transactions on Information Theory 23(2) (1977), 157–166: §II, (2.2)–(2.4), p. 159, and §III, Theorem 1, p. 161.

## Related topics

- [Orthogonality of the binary Krawtchouk polynomials](orthogonality-of-krawtchouk-polynomials.md)
- [Schrijver: semidefinite programming bounds strengthen Delsarte's bound](semidefinite-programming-bounds-for-binary-codes.md)
- [First McEliece-Rodemich-Rumsey-Welch bound](first-mrrw-bound.md)

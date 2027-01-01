# Popoviciu's formula for two coprime coefficients

Let $a$ and $b$ be coprime positive integers, and let $a'$ and $b'$ be integers such that $a a' - 1$ is divisible by $b$ and $b b' - 1$ is divisible by $a$. For a real number $t$ let $\{t\} = t - \lfloor t \rfloor$. Then for every integer $n \ge 0$ the number of pairs $(x, y)$ of nonnegative integers with $ax + by = n$ is

$$
\frac{n}{ab} - \Bigl\{ \frac{b' n}{a} \Bigr\} - \Bigl\{ \frac{a' n}{b} \Bigr\} + 1.
$$

## Expansion

Let $x_0 = b \{a' n / b\}$ and $y_0 = a \{b' n / a\}$. These are the integers with $0 \le x_0 < b$ and $0 \le y_0 < a$ for which $a x_0 - n$ is divisible by $b$ and $b y_0 - n$ is divisible by $a$. The integer solutions of $ax + by = n$ are the pairs $(x_0 + kb,\ z - ka)$ with $k \in \mathbb{Z}$, where $z = (n - a x_0)/b$. Both entries are nonnegative exactly if $0 \le k \le z/a$. Since $n \ge 0$ and $x_0 < b$, one has $z > -a$. So the number of these $k$ is $\lfloor z/a \rfloor + 1$, also if $z$ is negative. Finally $z - y_0$ is divisible by $a$, so $\lfloor z/a \rfloor = (z - y_0)/a = n/(ab) - x_0/b - y_0/a$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Beck and Robins for Popoviciu's theorem, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Solutions of a linear congruence](../../../Combinatorics/ramsey-theory/schur-rado-theorems/modular-schur-numbers/linear-congruence-solutions.md)

## Related topics

- [Sylvester's coin theorem](../../numerical-semigroups/sylvester-s-coin-theorem/sylvester-coin-theorem.md)

## Sources

- M. Beck and S. Robins, *Computing the Continuous Discretely*, Undergraduate Texts in Mathematics, Springer, 2007 (not read; unverified).

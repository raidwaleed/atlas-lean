# Nonempty meet of congruences of integers

For $a \in \mathbb{N}$ and $b \in \mathbb{Z}$ the *congruence* $a\mathbb{Z} + b$ is the set $\{a k + b \mid k \in \mathbb{Z}\}$ of integers, so that $0\mathbb{Z} + b = \{b\}$ and $1\mathbb{Z} + b = \mathbb{Z}$. Let $\mathcal{G}$ be the lattice of the empty set $\bot$ and of all congruences, ordered by inclusion, as in the [Granger congruence abstract domain](granger-congruence-abstract-domain.md). Let $a_1, a_2 \in \mathbb{N}$ and $b_1, b_2 \in \mathbb{Z}$. Then

$$
(a_1\mathbb{Z} + b_1) \sqcap (a_2\mathbb{Z} + b_2) \neq \bot \iff \gcd(a_1, a_2) \mid (b_1 - b_2),
$$

where $\gcd(0, 0) = 0$ and $0$ divides only $0$. The left side says that some $c \in \mathbb{Z}$ lies in both congruences, that is, that some $c \in \mathbb{Z}$ has $a_1 \mid (c - b_1)$ and $a_2 \mid (c - b_2)$.

See [Meet of congruences of integers with a common element](meet-of-integer-congruences.md) for the value of the meet, and [The solver returns nothing exactly when $\gcd(a, n) \nmid b$](../../../algebraic-and-numerical-algorithms/primality-and-modular-arithmetic/solving-linear-congruences/modular-linear-equation-solver-empty-iff.md) for the solvability of a linear congruence.

## Sources

- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, <https://doi.org/10.1561/2500000034>, author's PDF, Section 4.8, pp. 93–94.

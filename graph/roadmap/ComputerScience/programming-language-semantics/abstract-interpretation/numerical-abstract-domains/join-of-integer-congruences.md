# Join of congruences of integers

For $a \in \mathbb{N}$ and $b \in \mathbb{Z}$ the *congruence* $a\mathbb{Z} + b$ is the set $\{a k + b \mid k \in \mathbb{Z}\}$ of integers, so that $0\mathbb{Z} + b = \{b\}$ and $1\mathbb{Z} + b = \mathbb{Z}$. Let $\mathcal{G}$ be the lattice of the empty set $\bot$ and of all congruences, ordered by inclusion, as in the [Granger congruence abstract domain](granger-congruence-abstract-domain.md). Let $a_1, a_2 \in \mathbb{N}$ and $b_1, b_2 \in \mathbb{Z}$. The join of the two congruences in $\mathcal{G}$, the least element of $\mathcal{G}$ that contains both, is

$$
(a_1\mathbb{Z} + b_1) \sqcup (a_2\mathbb{Z} + b_2) = \gcd(a_1, a_2, |b_1 - b_2|)\,\mathbb{Z} + b_1,
$$

with $\gcd(0, 0, 0) = 0$.

See [Meet of congruences of integers with a common element](meet-of-integer-congruences.md) for the meet.

## Sources

- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, <https://doi.org/10.1561/2500000034>, author's PDF, Section 4.8, p. 93.

# Equality of congruences of integers

For $a \in \mathbb{N}$ and $b \in \mathbb{Z}$ the *congruence* $a\mathbb{Z} + b$ is the set $\{a k + b \mid k \in \mathbb{Z}\}$ of integers, so that $0\mathbb{Z} + b = \{b\}$ and $1\mathbb{Z} + b = \mathbb{Z}$. Let $a_1, a_2 \in \mathbb{N}$ and $b_1, b_2 \in \mathbb{Z}$. Then

$$
a_1\mathbb{Z} + b_1 = a_2\mathbb{Z} + b_2 \iff a_1 = a_2 \text{ and } a_1 \mid (b_1 - b_2),
$$

where $0$ divides only $0$.

See [Granger congruence abstract domain](granger-congruence-abstract-domain.md) for the lattice that these sets form together with the empty set, and [Inclusion of congruences of integers](inclusion-of-integer-congruences.md) for the order.

## Sources

- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, <https://doi.org/10.1561/2500000034>, author's PDF, Section 4.8, pp. 93–94, for the inclusion of congruences. The criterion for equality is derived here from [Inclusion of congruences of integers](inclusion-of-integer-congruences.md), by inclusion in both directions.

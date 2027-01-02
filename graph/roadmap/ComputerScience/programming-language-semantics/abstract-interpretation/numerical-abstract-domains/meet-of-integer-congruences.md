# Meet of congruences of integers with a common element

For $a \in \mathbb{N}$ and $b \in \mathbb{Z}$ the *congruence* $a\mathbb{Z} + b$ is the set $\{a k + b \mid k \in \mathbb{Z}\}$ of integers, so that $0\mathbb{Z} + b = \{b\}$ and $1\mathbb{Z} + b = \mathbb{Z}$. Let $\mathcal{G}$ be the lattice of the empty set $\bot$ and of all congruences, ordered by inclusion, as in the [Granger congruence abstract domain](granger-congruence-abstract-domain.md). Let $a_1, a_2 \in \mathbb{N}$ and $b_1, b_2 \in \mathbb{Z}$. Suppose that some $c \in \mathbb{Z}$ lies in both congruences, that is, $a_1 \mid (c - b_1)$ and $a_2 \mid (c - b_2)$, where $0$ divides only $0$. Then the meet of the two congruences in $\mathcal{G}$ is exact, it is their intersection, and

$$
(a_1\mathbb{Z} + b_1) \sqcap (a_2\mathbb{Z} + b_2) = \operatorname{lcm}(a_1, a_2)\,\mathbb{Z} + c,
$$

with $\operatorname{lcm}(0, a) = \operatorname{lcm}(a, 0) = 0$ for every $a \in \mathbb{N}$.

See [Nonempty meet of congruences of integers](nonempty-meet-of-integer-congruences.md) for the existence of such a $c$, and [Join of congruences of integers](join-of-integer-congruences.md) for the join.

## Sources

- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, <https://doi.org/10.1561/2500000034>, author's PDF, Section 4.8, pp. 93–94.

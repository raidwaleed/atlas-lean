# A strictly descending chain of integer intervals

Write $\alpha$ for abstraction in the [integer interval domain](interval-abstract-domain-and-galois-connection.md) and $\sqsubset$ for its strict order. For each natural number $n$, starting at zero, put

$$
I_n=\alpha(\{z\in\mathbb Z\mid n\le z\}).
$$

The sequence is strictly decreasing: for all natural numbers $m < n$, we have $I_n\sqsubset I_m$.

## Proof sketch

For $m < n$, the ray starting at $n$ lies in the ray starting at $m$, so $I_n\sqsubseteq I_m$. But $m$ belongs to the concretization of $I_m$ and not to that of $I_n$, whose lower endpoint is at least $n$.

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Section 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2, <https://doi.org/10.1561/2500000034>

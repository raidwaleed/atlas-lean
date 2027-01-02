# Reaction cones of a realizing network

For a [reaction network](../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md) $N$ with a finite set $S$ of species and finitely many reactions between complexes in $\mathbb{R}^S$, and for $y \in \mathbb{R}^S$, let $\mathrm{Cone}_N(y) \subseteq \mathbb{R}^S$ be the set of the linear combinations with nonnegative coefficients of the vectors $y' - y$ for the reactions $y \to y'$ of $N$ with the source $y$; it is $\{0\}$ when $y$ is the source of no reaction.

Let $N$ and $N'$ be two such networks on the same species, and let $N$ be [realizable by](realizability-of-a-reaction-network-by-another.md) $N'$. Then for every $y \in \mathbb{R}^S$:

- $\mathrm{Cone}_N(y) \subseteq \mathrm{Cone}_{N'}(y)$;
- if $N$ has a reaction $y \to y'$ with $y' \ne y$, then so has $N'$, possibly with a different product complex.

## Remarks

The two conditions do not imply that $N$ is realizable by $N'$ with positive rate constants. Let $N$ have the single reaction $0 \to (1, 0)$, and let $N'$ have the reactions $0 \to (1, 0)$ and $0 \to (0, 1)$. The conditions hold, but with positive rate constants the vector field of $N'$ has a positive second coordinate, while the second coordinate of the vector field of $N$ is zero. This is not part of the formal statement.

If the rate constants of $N'$ may also be $0$, then $N$ is realizable by $N'$ if and only if $\mathrm{Cone}_N(y) \subseteq \mathrm{Cone}_{N'}(y)$ for every $y \in \mathbb{R}^S$. This is not part of the formal statement.

## Proof sketch

The functions $x^y$ for distinct $y$ are linearly independent on $\mathbb{R}^S_{>0}$, so in a realization the sums $\sum \kappa_r (y'_r - y)$ over the reactions with source $y$ agree for $N$ and $N'$. For $N'$ this sum lies in $\mathrm{Cone}_{N'}(y)$. Letting all rate constants of $N$ except the one of a chosen reaction $y \to y'$ tend to zero, and using that $\mathrm{Cone}_{N'}(y)$ is closed, one gets $y' - y \in \mathrm{Cone}_{N'}(y)$. If $y' \ne y$, this cone is not $\{0\}$, so $N'$ has a reaction from $y$ to another complex.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Section 2.2 and Theorem 2.8, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).

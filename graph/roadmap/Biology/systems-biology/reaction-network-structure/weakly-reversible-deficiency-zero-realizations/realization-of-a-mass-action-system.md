# Realization of a mass-action system

Let $S$ be a finite set of species. For a [reaction network](../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md) $N$ with finitely many reactions $y_r \to y'_r$ between complexes in $\mathbb{R}^S$ and rate constants $\kappa_r \in \mathbb{R}$, the mass-action vector field is

$$
f_{N,\kappa}(x) = \sum_r \kappa_r\, x^{y_r} (y'_r - y_r), \qquad x^y = \prod_{s \in S} x_s^{y_s} \text{ with real exponents,}
$$

for $x \in \mathbb{R}^S_{>0}$. Let $N$ and $N'$ be two such networks on the same species, with rate constants $\kappa$ and $\kappa'$. The system $(N', \kappa')$ is called a *realization* of $(N, \kappa)$ when

$$
f_{N',\kappa'}(x) = f_{N,\kappa}(x) \qquad \text{for all } x \in \mathbb{R}^S_{>0} .
$$

See [Realizability of a reaction network by another](realizability-of-a-reaction-network-by-another.md) for networks with free rate constants.

## Remarks

The two networks may have different complexes and different reactions. The definition does not ask for positive rate constants; the [uniqueness theorem](uniqueness-of-weakly-reversible-deficiency-zero-realizations.md) and the notions of realizability do. The relation is symmetric and transitive. This is not part of the definition.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Definition 2.6, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).

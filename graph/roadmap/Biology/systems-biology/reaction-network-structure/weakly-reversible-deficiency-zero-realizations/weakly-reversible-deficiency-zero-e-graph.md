# Weakly reversible deficiency-zero E-graph

An [E-graph](../../../population-dynamics/lotka-volterra-predator-prey-model/egraph.md) $G$ in $\mathbb{R}^n$ is a finite directed graph whose vertices are distinct points of $\mathbb{R}^n$ and in which no edge goes from a vertex to itself. It is read as a reaction network on $n$ species with one reaction $y \to y'$ for each edge from $y$ to $y'$. Let $V$ be its vertex set, let $\ell$ be the number of its linkage classes, that is, of the connected components of the underlying undirected graph on $V$, and let its stoichiometric subspace $H_G \subseteq \mathbb{R}^n$ be the span of the vectors $y' - y$ for the edges from $y$ to $y'$. The E-graph $G$ is called *weakly reversible of deficiency zero*, or $\mathrm{WR}_0$, when both conditions hold:

- for every edge from $y$ to $y'$ there is a directed path of edges from $y'$ back to $y$;
- the deficiency $|V| - \ell - \dim H_G$ is zero.

See [Uniqueness of weakly reversible deficiency-zero realizations](uniqueness-of-weakly-reversible-deficiency-zero-realizations.md) for the mass-action systems of such graphs.

## Remarks

Vertices without edges are allowed. Adding or removing one changes neither the deficiency nor the reactions. This is not part of the definition.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Definitions 2.2 and 2.3 and Section 2.3, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).

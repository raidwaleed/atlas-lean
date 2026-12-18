# Projective phylogenetic variety of the general Markov model

Let $T$ be a finite tree with at least two distinctly labeled leaves and no internal vertex of degree less than three. Fix a positive number of states $\kappa$ and a root vertex $r$. Let $L$ be the leaf set and write $[\kappa]^L$ for the set of leaf assignments. For a complex vector $\pi$ indexed by $[\kappa]$ and a complex $\kappa\times\kappa$ matrix on each edge directed away from $r$, collected in $M$, let $\phi_r(\pi,M)\in\mathbb C^{[\kappa]^L}$ be the [joint distribution of the leaf states](general-markov-flattening/leaf-dist.md), with $L$ as the set of taxa and its inclusion in the vertex set as the leaf map. The parameters are normalized if the entries of $\pi$ sum to one and every row of every edge matrix sums to one ([Is Complex Stochastic](general-markov-flattening/is-complex-stochastic.md)). With this choice of root, the projective phylogenetic variety is the Zariski closure in $\mathbb P(\mathbb C^{[\kappa]^L})$ of the points $[\phi_r(\pi,M)]$ as $(\pi,M)$ ranges over the normalized complex parameters. The notation $[P]$ denotes the line spanned by a nonzero tensor $P$; the parametrized tensors are nonzero because their entries sum to one.

## Depends on

- [Leaf Dist](general-markov-flattening/leaf-dist.md)
- [Is Complex Stochastic](general-markov-flattening/is-complex-stochastic.md)

## Proof depends on

None.

## Sources

- E. S. Allman and J. A. Rhodes, Phylogenetic ideals and varieties for the general Markov model, Advances in Applied Mathematics 40 (2008), 127–148, doi:10.1016/j.aam.2006.10.002; arXiv:math/0410604v2, Section 2, projective closure after Lemma 1, p. 8.

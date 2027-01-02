# Regular points are dense in a hypersurface piece of an analytic set

Let $U\subseteq\mathbb C^n$ be open with $n\ge1$, and let $X$ be an analytic subvariety of $U$ of dimension $n-1$. Let $M$ be a hypersurface piece in $X$: a subset $M\subseteq X$ such that for every $p\in M$, after permuting the coordinates, there are open sets $V\subseteq\mathbb C^{n-1}$, $W\subseteq\mathbb C$ with $p\in V\times W\subseteq U$ and a holomorphic function $h:V\to W$ for which

$$
M\cap(V\times W)=\{(z,h(z)):z\in V\}.
$$

So $M$ is an $(n-1)$-dimensional complex submanifold, but it need not be closed in $U$. Consider the points $p\in M$ that have an open neighborhood $N\subseteq U$ with

$$
X\cap N=X_{\rm reg}\cap N=M\cap N.
$$

These points form an open and dense subset of $M$, and they are regular points of $X$ of dimension $n-1$. In particular, a nonempty hypersurface piece in $X$ is never contained in the singular locus of $X$.

## Depends on

- [Complex analytic subvariety of an open set](analytic-subvariety-of-an-open-set.md)
- [Regular and singular points of a complex analytic subvariety](regular-point-as-a-holomorphic-graph.md)
- [Local dimension, dimension and pure dimension of an analytic set](dimension-and-pure-dimension.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Dense subset of a topological space](../../../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): holomorphy of a local equation of $X$ after a holomorphic change of coordinates.
- [The complement of the zero set is dense](../subset-closure-set-of-ne-zero.md): used for this equation and for its restrictions to one variable.
- [Order of vanishing as a local factorisation](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/analytic-order-eq-nat-cast.md): used for these restrictions.
- [Weierstrass preparation theorem](../../weierstrass-preparation.md): used for this equation at points of $M$.

## Sources

- Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §6.6, Exercise 6.6.4, p. 190, which asks for the proof; the result is used in the proofs of Theorem 6.6.1 (p. 189) and Theorem 6.6.5 (p. 192). Regular points and dimension are those of §6.5, Definitions 6.5.5 and 6.5.7, pp. 185–186.

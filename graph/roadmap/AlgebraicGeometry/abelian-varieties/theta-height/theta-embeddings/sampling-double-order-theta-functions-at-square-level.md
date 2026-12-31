# Sampling double-order theta functions at square level

Let $g\ge1$, $\tau$ a Siegel period matrix of size $g$, $r\ge2$ even and $n=r^2$. If $f\in T_{2n}$ vanishes at every $(u+\tau v)/n$ for $u,v\in\mathbb Z^g$, then $f=0$.

In fact the points $(u+\tau v)/(2r)$ suffice. The change of representatives of a point in the torus only multiplies a value by a nonzero scalar.

## Depends on

- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [Period matrices](../period-matrices.md), for the lattice and its principal polarization.
- [Torsion point](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/torsion-point.md)
- [Theta functions of a given order and their residue basis](order-theta-functions-and-their-residue-basis.md)
- [Riemann theta function](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md)

## Proof depends on

- [Quasi-periodicity of the Riemann theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-add-int-cast-and-add-mul-v.md)
- [The Riemann theta function is holomorphic in $z$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/differentiable-riemann-theta.md)
- [Lower bound for half-integral theta constants](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md)
- [Theta function with characteristic as a translate](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char-eq-exp-mul-riemann-th.md)
- [Identity principle for analytic functions](../../../../Analysis/complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md), to avoid two proper zero loci at once.
- [Common eigenvector of commuting endomorphisms](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/commuting-families-and-joint-eigenvectors/exists-common-eigenvector-of-commute.md), applied on invariant subspaces.
- [Joint eigenvectors with distinct eigenvalue systems](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/commuting-families-and-joint-eigenvectors/exists-eq-of-sum.md), to separate the joint eigenspaces.
- [An independent family of size the dimension spans](../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md)

## Expansion

Check the order and sampling denominator. In the variable $w=rz$, take half-period shifts along the standard vectors and the columns of $\tau$ with their exponential corrections. Their squares commute with every one of these shifts. Exhibit a product of two translated theta functions times an exponential, nonzero at zero, in each joint eigenspace of the squares. A nonzero invariant subspace of such a space has dimension at least $2^g$ by independent sign changes of the eigenvalues for the shifts along the standard vectors. Count dimensions before applying this to the kernel of evaluation.

## Sources

- J.-I. Igusa, *Theta Functions*, Grundlehren 194, Springer, 1972, Chapters IV and V, for context on theta constants and equations. The argument here uses translation operators.

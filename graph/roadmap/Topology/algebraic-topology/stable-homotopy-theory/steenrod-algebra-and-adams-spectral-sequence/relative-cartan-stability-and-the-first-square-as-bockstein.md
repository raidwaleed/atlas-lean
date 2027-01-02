# Relative Cartan stability and the first square as Bockstein

Use singular cohomology with coefficients in $\mathbb F_2$ on CW pairs,
with $H^n(X)=H^n(X,\varnothing)$. Fix any [equivariant higher diagonal](equivariant-higher-diagonals-and-descent-of-relative-self-products.md)
with the stated face and normalization properties. For an $n$-cocycle $a$
and integers $i,n\ge0$, use
$S^i[a]=[a\smile_{n-i}a]$ for $i\le n$ and $S^i[a]=0$ for $i>n$.
These operations satisfy the [mod-two square axioms](mod-two-square-family.md).

For the connecting map $\delta:H^n(A)\to H^{n+1}(X,A)$ of a CW pair,
$S^i\delta=\delta S^i$. They also commute with the reduced suspension
isomorphism $\sigma:\widetilde H^n(Y)\to\widetilde H^{n+1}(\Sigma Y)$
for pointed CW complexes $Y$.

For a CW complex $X$ and subcomplexes $A,B$, assume the triad is excisive
in the sense of the [relative cup pairing](relative-cup-pairing-mod-two.md):
the inclusion of $C^*(X,A\cup B;\mathbb F_2)$ into the cochains on $X$
vanishing separately on the chains of $A$ and of $B$ induces an isomorphism
on cohomology. For integers $p,q,k\ge0$, $x\in H^p(X,A)$ and $y\in H^q(X,B)$,

$$
S^k(x\smile y)=\sum_{i=0}^k S^i(x)\smile S^{k-i}(y)
\quad\text{in }H^{p+q+k}(X,A\cup B).
$$

On every CW pair $(X,A)$, the map $S^1:H^n(X,A)\to H^{n+1}(X,A)$ is
the connecting homomorphism of the coefficient sequence

$$
0\longrightarrow\mathbb Z/2\xrightarrow{1\mapsto2}\mathbb Z/4
\xrightarrow{\bmod\,2}\mathbb Z/2\longrightarrow0.
$$

## Depends on

- [Equivariant higher diagonals and descent of relative self-products](equivariant-higher-diagonals-and-descent-of-relative-self-products.md)
- [Axioms for a family of mod-2 squares](mod-two-square-family.md)
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md) and [the cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md), including stability under reduced suspension.
- [Relative cup pairing for an excisive CW triad](relative-cup-pairing-mod-two.md)
- [Short exactness of coefficient cochains for projective chains](../../../../CategoryTheory/homological-algebra/complexes-and-homology/hom-complexes-and-coefficients/exact-hom-cochain-sequences-in-both-input-direct/hom-cochain-complex-coefficient-functor-2.md), for the mod-four coefficient sequence.

## Proof depends on

- [Contractibility of a cone](../../homotopy-theory/contractibility-and-local-contractibility/cone-contractible.md) and the identification of relative cohomology of a CW pair with reduced cohomology of its quotient.
- [Collapsing a contractible CW subcomplex](../../homotopy-theory/cw-collapse-contractible-subcomplex-homotopy-equivalence.md), for the arc over the basepoint vertex when passing to reduced suspension.
- [Eilenberg–Zilber comparison](../../homology-cohomology/eilenberg-zilber-theorem.md) and [acyclic models](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/acyclic-models-theorem.md) for the equivariant fourfold diagonal comparison.
- [Computing the integral Bockstein at two on cocycles](../../homology-cohomology/part-01/integral-bockstein-on-cocycles.md), with lifts vanishing on the subcomplex for relative cochains.

## Expansion

Include the first unstable degree when comparing connecting maps. Check
the Cartan identity on the separate vanishing conditions before using
excision. Distinguish an integral cochain lift from its reduction modulo four.

## Sources

- [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (1962, Chapter I, Sections 1–2, and Chapter VII)][steenrodEpstein1962] (not read; unverified), for the conventions on squares, stability and the coefficient sequence. The comparisons are derived here.

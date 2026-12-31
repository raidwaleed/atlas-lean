# Contracted loci and the residual branch discriminant

In the complex Hurwitz branch locus $M$, let $M_j$ be an irreducible component whose general map has a contracted component with image different from $\infty$. Identify $L_\infty$ with $\operatorname{Sym}^r\mathbb P^1$ by removing the prescribed $k\cdot\infty$. The image of $M_j$ lies in the discriminant of divisors having a repeated point. Consequently for every class $\Gamma_j$ of dimension $r$ in the **unlocalized** equivariant Chow group of $M_j$,

$$\int_{M_j}\mathrm{br}^*[p]\cap\Gamma_j=0,\qquad p=k\cdot\infty+r\cdot0.$$

Here the torus scales the target fixing $0$ and $\infty$, and the restricted branch map is proper and equivariant.

## Depends on

- [Simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md)
- [Equivariant Chow groups](../../../../../intersection-theory/equivariant-chow-groups-and-torus-localization/algebraic-equivariant-chow-models/equivariant-chow.md). Use rational coefficients and the dimension grading.

## Proof depends on

- [Simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md), for the branch number of a contracted connected special locus.
- [Stability inequality component by component](../../../stable-marked-curve/stability-inequality-iff.md). Each contracted rational component must have at least three special points, since otherwise it admits [infinitely many automorphisms](../../stable-curves-and-deligne-mumford/instability-and-infinite-automorphism-groups.md) fixing the attaching points.
- Equivariant Chow groups of a scheme vanish in dimensions greater than its dimension, before localization, by the dimension shift on finite free approximations using a [punctured coordinate block](../../../../../intersection-theory/equivariant-chow-groups-and-torus-localization/finite-torus-borel-approximation-models/approximation-open.md).
- The equivariant Chow projection formula for proper maps of Deligne–Mumford stacks, with a pulled-back operational class.

## Expansion

Check that the contracted locus in the source is away from infinity. Take the full connected contracted subcurve of genus $h$ with $s$ incident branches. If $h=0$ it is a tree and stability forces $s\ge3$. Otherwise $s\ge1$ suffices. Bound the branch number below by two. The repeated-point locus is the image of $(z,D)\mapsto 2z+D$ for $r\ge2$ and empty otherwise. Push through this closed locus before inverting the parameter.

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, DOI 10.1023/A:1021791611677, for the localization problem.

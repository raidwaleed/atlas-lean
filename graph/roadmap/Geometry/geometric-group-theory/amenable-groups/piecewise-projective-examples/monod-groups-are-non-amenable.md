# Non-amenability of H(A) for A different from the integers

For every [subring](../../../../Algebra/rings-and-fields/subring-with-identity.md) $A \le \mathbb{R}$ with $1 \in A$ and $A \neq \mathbb{Z}$, [Monod's group $H(A)$](monod-piecewise-projective-homeomorphism-groups.md) admits no [left-invariant mean](../left-invariant-mean.md).

## Depends on

- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Monod's groups of piecewise projective homeomorphisms](monod-piecewise-projective-homeomorphism-groups.md)
- [Left-invariant mean on a group](../left-invariant-mean.md)

## Proof depends on

- [Countable dense subrings in Monod's non-amenability argument](countable-dense-subring-of-a-real-subring.md)
- [Density of countable projective subgroups](density-of-countable-projective-subgroups.md)
- [Orbit comparison for Monod's piecewise projective groups](monod-projective-orbit-comparison.md)
- [Monod's groups as a bundle](monod-groups.md)
- [The real projective line](real-projective-line.md)
- [The point at infinity of the real projective line](infinity.md)
- [Projective action of SL₂(A) on the real projective line](projective-map.md)
- [Subgroups of groups with a left-invariant mean admit one](../invariant-means/invariant-means-pass-to-subgroups.md)
- [Zimmer-amenable G-space](../../../../GroupTheory/extensions-and-cohomology/continuous-bounded-cohomology/zimmer-amenable-g-space.md)
- [Countable Borel equivalence relations and their amenability](amenable-countable-borel-equivalence-relations.md)
- [Orbit equivalence relations of countable amenable groups are amenable](orbit-equivalence-relations-of-amenable-group-actions.md)
- [Countable dense subgroups of PSL₂(ℝ) have non-amenable orbit relations on the projective line](dense-subgroups-of-psl2-have-non-amenable-orbit-relations.md)

## Expansion

- Put $G=\mathrm{PSL}_2(\mathbb R)$, with the class of Haar measure, and let $\Gamma\le G$ be a countable dense [subgroup](../../../../GroupTheory/group-basics/subgroup.md). Prove that the equivalence relation $\{(x,y)\in G\times G:yx^{-1}\in\Gamma\}$ is not [amenable](amenable-countable-borel-equivalence-relations.md) for this measure class (Monod, Proof of Theorem 1, citing Carrière and Ghys, Théorème 3). The measure matters: for a probability measure on one coset $\Gamma x$ the relation is amenable.
- Prove that amenability of a measurable action is preserved under extensions (Monod, Proof of Theorem 1, citing Zimmer and Adams, Elliott and Giordano). It is used for the action of $\Gamma$ on $G$, an extension of its action on $\mathbb P^1(\mathbb R)$, where the measure class is that of Lebesgue measure on $\mathbb R$ and $\infty$ has measure $0$.
- Prove that a non-trivial element of $\mathrm{PSL}_2(\mathbb R)$ has at most two fixed points on the real projective line (Monod, Proof of Theorem 1, stated without proof).
- Deduce the theorem for a countable dense subring $A'\le A$ with $1\in A'$. The orbit relation of $\mathrm{PSL}_2(A')$ on $\mathbb P^1(\mathbb R)$ is not amenable. Off the orbit of $\infty$, which is countable and hence of measure $0$, it is the orbit relation of the countable group $H(A')$ by the [orbit comparison](monod-projective-orbit-comparison.md). An amenable group would have an amenable orbit relation, so $H(A')$ admits no left-invariant mean, and neither does $H(A)$, which contains it (Monod, Proof of Theorem 1).

## Sources

- Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad. Sci. USA 110 (2013), no. 12, 4524–4527, [DOI 10.1073/pnas.1218426110](https://doi.org/10.1073/pnas.1218426110); [arXiv:1209.5229v2](https://arxiv.org/abs/1209.5229v2), Theorem 1; section “Non-amenability”, Proof of Theorem 1 and the paragraph preceding it.

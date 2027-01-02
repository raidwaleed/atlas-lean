# Extending principal bundle morphisms across a CW pair

Let $(X,A)$ be a CW pair whose inclusion $A\hookrightarrow X$ is a weak
homotopy equivalence. Let $G$ be a topological group and let $p:P\to X$
and $q:Q\to X$ be principal $G$-bundles. For $x\in X$, write $P_x$ and
$Q_x$ for the fibres at $x$ and $\mathcal I_x$ for the set of
$G$-equivariant homeomorphisms $P_x\to Q_x$.

A section $s$ of the isomorphism bundle chooses $s_x\in\mathcal I_x$
for each $x\in X$. Continuity of the section means that the evaluation
map $z\mapsto s_{p(z)}(z)$ from $P$ to $Q$ is continuous.

For every continuous $G$-equivariant map $u:P|_A\to Q|_A$ over $A$,
there is a continuous section $s$ with $s_a=u|_{P_a}$ for every $a\in A$.

## Expansion

Isolate the local charts of the isomorphism bundle and the relative
homotopy lifting property of Serre fibrations for CW pairs.

## Depends on

- [Principal bundles and associated bundles](principal-bundle-classes.md)
- [Topological group](../../../topological-groups/topological-group.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [CW pairs](../../homotopy-theory/cw-subcomplex.md)
- [Weak homotopy equivalence](../../homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Continuous map](../../../topological-spaces/continuous-map.md)

## Proof depends on

- [Morphisms of principal bundles are isomorphisms](principal-bundle-morphism.md)
- [Whitehead’s theorem for subcomplex inclusions](../../homotopy-theory/higher-homotopy-groups/whitehead-theorem.md)
- [Fibre bundle projections are Serre fibrations](../../../not-yet-classified/serre-lifting/is-serre-fibration-proj.md)
- [Lifting a disk homotopy with prescribed boundary values](../../spectral-sequences/relative-disk-lifting.md)
- [Gluing prescribed disk maps](../../../not-yet-classified/cellular-extension/exists-unique-extension-with-cells.md)
- [Product of a quotient map with the identity on a locally compact space](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Stephen A. Mitchell, *Notes on principal bundles and classifying spaces*, University of Washington, June 2011, §6, Corollary 6.4, pp. 13–14, and §7, Proposition 7.1 and Lemma 7.2, p. 14.

The formulation in terms of sections is derived here.

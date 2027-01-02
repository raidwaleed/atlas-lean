# Fiberwise criterion for equivalences of categories fibered in groupoids

Let $\mathcal{C}$ be a category, and let $p \colon \mathcal{S} \to \mathcal{C}$ and $p' \colon \mathcal{S}' \to \mathcal{C}$ be categories fibered in groupoids, that is, fibered categories whose fibers are groupoids. Let $G \colon \mathcal{S} \to \mathcal{S}'$ be a functor over $\mathcal{C}$, so that $p' \circ G = p$.

For $U \in \operatorname{Ob}(\mathcal{C})$, the fiber $\mathcal{S}_U$ is the category of the objects $x$ of $\mathcal{S}$ with $p(x) = U$ and of the morphisms of $\mathcal{S}$ over $\mathrm{id}_U$, and $G$ induces a functor $G_U \colon \mathcal{S}_U \to \mathcal{S}'_U$.

The functor $G$ is an **equivalence over $\mathcal{C}$** if there exist a functor $H \colon \mathcal{S}' \to \mathcal{S}$ over $\mathcal{C}$ and natural isomorphisms $G \circ H \Rightarrow \mathrm{id}_{\mathcal{S}'}$ and $H \circ G \Rightarrow \mathrm{id}_{\mathcal{S}}$ over $\mathrm{id}_{\mathcal{C}}$, that is, natural isomorphisms whose components lie over identity morphisms of $\mathcal{C}$.

**Theorem.** The functor $G$ is an equivalence over $\mathcal{C}$ if and only if for every $U \in \operatorname{Ob}(\mathcal{C})$ the functor $G_U \colon \mathcal{S}_U \to \mathcal{S}'_U$ is an equivalence of categories.

See [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md) for equivalent descriptions of these categories, and [Stack condition under an equivalence of categories fibered in groupoids](stack-condition-under-an-equivalence-of-categories-fibered-in-groupoids.md) for the stack condition.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 003Z](https://stacks.math.columbia.edu/tag/003Z)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Proposition 3.36, p. 62.

## Related topics

- [Hom](../fppf-stacks-atlases-and-small-sites/fppf-stacks/hom.md)
- [Is Fiberwise Equiv](../fppf-stacks-atlases-and-small-sites/fppf-stacks/is-fiberwise-equiv.md)

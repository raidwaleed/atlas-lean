# Stack condition under an equivalence of categories fibered in groupoids

Let $\mathcal{C}$ be a category with a [Grothendieck topology](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md) $J$.

For categories $\mathcal{X}$ and $\mathcal{Y}$ over $\mathcal{C}$, let $\operatorname{Hom}_{\mathcal{C}}(\mathcal{X}, \mathcal{Y})$ be the category of functors $\mathcal{X} \to \mathcal{Y}$ over $\mathcal{C}$, whose morphisms are the natural transformations with all components over identity morphisms of $\mathcal{C}$. For $U \in \operatorname{Ob}(\mathcal{C})$, the slice category $\mathcal{C}/U$ is a category over $\mathcal{C}$ by $(V \to U) \mapsto V$. A sieve $R$ on $U$ gives the full subcategory $\mathcal{C}/R$ of $\mathcal{C}/U$ whose objects are the morphisms $V \to U$ that belong to $R$.

A category $\mathcal{S}$ over $\mathcal{C}$ is a **stack in groupoids** for $J$ if it is a fibered category, its fibers are groupoids, and for every $U \in \operatorname{Ob}(\mathcal{C})$ and every covering sieve $R \in J(U)$ the restriction functor

$$
\operatorname{Hom}_{\mathcal{C}}(\mathcal{C}/U, \mathcal{S}) \longrightarrow \operatorname{Hom}_{\mathcal{C}}(\mathcal{C}/R, \mathcal{S})
$$

is an equivalence of categories.

**Theorem.** Let $\mathcal{S}$ and $\mathcal{S}'$ be categories fibered in groupoids over $\mathcal{C}$, that is, fibered categories whose fibers are groupoids, and let $G \colon \mathcal{S} \to \mathcal{S}'$ be an equivalence over $\mathcal{C}$. Then $\mathcal{S}$ is a stack in groupoids for $J$ if and only if $\mathcal{S}'$ is a stack in groupoids for $J$.

See [Fiberwise criterion for equivalences of categories fibered in groupoids](equivalence-criteria-for-stacks-in-groupoids.md) for fibers and for equivalences over $\mathcal{C}$.

## Remarks

The source's claims beyond the statement above.

When $\mathcal{C}$ is a site and stacks in groupoids are defined by descent data for the coverings of the site, as in [Descent of objects and morphisms in stacks in groupoids](descent-of-objects-and-morphisms-in-stacks-in-groupoids.md), the same holds: if $\mathcal{S}$ and $\mathcal{S}'$ are categories fibered in groupoids that are equivalent over $\mathcal{C}$, then $\mathcal{S}$ is a stack in groupoids over $\mathcal{C}$ if and only if $\mathcal{S}'$ is a stack in groupoids over $\mathcal{C}$. Derived here, with condition 2 of that page: for every covering $\mathcal{U}$ of $U$, with $\mathrm{DD}(\mathcal{S}, \mathcal{U})$ the category of descent data of $\mathcal{S}$ relative to $\mathcal{U}$, an equivalence over $\mathcal{C}$ induces equivalences $\mathcal{S}_U \to \mathcal{S}'_U$ and $\mathrm{DD}(\mathcal{S}, \mathcal{U}) \to \mathrm{DD}(\mathcal{S}', \mathcal{U})$, which commute up to isomorphism with the canonical functors $\mathcal{S}_U \to \mathrm{DD}(\mathcal{S}, \mathcal{U})$ and $\mathcal{S}'_U \to \mathrm{DD}(\mathcal{S}', \mathcal{U})$. So one canonical functor is an equivalence if and only if the other one is.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 042X](https://stacks.math.columbia.edu/tag/042X)).

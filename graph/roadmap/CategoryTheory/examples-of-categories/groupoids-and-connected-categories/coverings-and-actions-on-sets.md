# Coverings of a groupoid and its actions on sets

Fix a universe; all sets, also the sets of objects and arrows of small groupoids, are small in this universe, and $\mathsf{Set}$ is its category of sets. Let $\mathsf B$ be a small groupoid; it may be empty or not connected. A *covering* of $\mathsf B$ is a functor $p \colon \mathsf E \to \mathsf B$ from a small groupoid $\mathsf E$ such that for every object $e$ of $\mathsf E$ and every arrow $\beta \colon p(e) \to b$ of $\mathsf B$ there is exactly one arrow $\varepsilon$ of $\mathsf E$ with source $e$ and $p(\varepsilon) = \beta$. A functor $p$ with this property need not be surjective on objects. Let $\mathsf{Cov}(\mathsf B)$ be the category whose objects are the coverings of $\mathsf B$ and whose arrows from $p \colon \mathsf E \to \mathsf B$ to $p' \colon \mathsf E' \to \mathsf B$ are the functors $h \colon \mathsf E \to \mathsf E'$ with $p' h = p$.

An *action* of $\mathsf B$ on sets is a functor $F \colon \mathsf B \to \mathsf{Set}$. Let $\mathsf B_F$ be the groupoid whose objects are the pairs $(b, x)$ of an object $b$ of $\mathsf B$ and an element $x \in F(b)$, and whose arrows $(b, x) \to (b', x')$ are the arrows $\beta \colon b \to b'$ of $\mathsf B$ with $F(\beta)(x) = x'$, with the composition of $\mathsf B$. Then the projection $\mathsf B_F \to \mathsf B$, $(b, x) \mapsto b$, is a covering.

Sending $F$ to this covering, and a natural transformation $\alpha \colon F \to G$ to the functor $\mathsf B_F \to \mathsf B_G$ with $(b, x) \mapsto (b, \alpha_b(x))$ that sends each arrow given by $\beta$ to the arrow given by $\beta$, defines an equivalence from the category of functors $\mathsf B \to \mathsf{Set}$ and natural transformations to $\mathsf{Cov}(\mathsf B)$.

## Expansion

The arrow of $\mathsf B_F$ with source $(b, x)$ over $\beta \colon b \to b'$ is the one with target $(b', F(\beta)(x))$. An arrow $\mathsf B_F \to \mathsf B_G$ of $\mathsf{Cov}(\mathsf B)$ sends $(b, x)$ to an object $(b, \alpha_b(x))$, and it sends the arrow given by $\beta$ to the arrow with source $(b, \alpha_b(x))$ over $\beta$. Comparison of the targets shows that the maps $\alpha_b$ are natural. So the functor is full and faithful. For a covering $p \colon \mathsf E \to \mathsf B$ let $F(b)$ be the set of the objects $e$ with $p(e) = b$, and for $\beta \colon b \to b'$ let $F(\beta)(e)$ be the target of the arrow with source $e$ over $\beta$. By uniqueness $F$ is a functor, and $(b, e) \mapsto e$ gives an isomorphism from $\mathsf B_F$ to $\mathsf E$ over $\mathsf B$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Brown's book for covering morphisms of groupoids and their relation to actions, compare the statement with it and give the place.

## Depends on

- [Groupoid](groupoid.md)
- [Functor](../../categories-and-functors/functor.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)
- [Equivalence of categories](../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Proof depends on

- [A full, faithful and essentially surjective functor is an equivalence](../../categories-and-functors/isomorphisms-equivalences-and-transport/functor-as-equivalence.md)

## Related topics

- [Vertex groups and fibres of a covering of groupoids](vertex-groups-and-fibres-of-a-covering.md)

## Sources

- R. Brown, *Topology and Groupoids*, BookSurge, 2006 (not read; unverified).
- P. J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold Mathematical Studies 32, Van Nostrand Reinhold, 1971 (not read; unverified).

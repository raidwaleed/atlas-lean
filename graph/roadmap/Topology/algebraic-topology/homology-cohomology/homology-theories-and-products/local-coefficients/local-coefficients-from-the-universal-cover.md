# Homology and cohomology with local coefficients from the universal cover

Let $X$ be a path-connected, locally path-connected and semilocally simply connected space, for example a nonempty connected CW complex, and let $p : \widetilde X \to X$ be a covering map with $\widetilde X$ simply connected. Let $\Gamma$ be the group of deck transformations of $p$, which acts on $\widetilde X$ from the left, and let $C_\bullet(\widetilde X)$ be the integral singular chain complex of $\widetilde X$, a complex of left modules over the group ring $\mathbb{Z}[\Gamma]$.

Let $\mathcal{L}$ be a local system of abelian groups on $X$, with transport $\tau_\gamma : \mathcal{L}_x \to \mathcal{L}_y$ along a path $\gamma$ from $x$ to $y$. Let $M$ be the group of all families $s = (s_e)_{e \in \widetilde X}$ with $s_e \in \mathcal{L}_{p(e)}$ and $\tau_{p \circ \gamma}(s_e) = s_{e'}$ for every path $\gamma$ in $\widetilde X$ from a point $e$ to a point $e'$. The group $\Gamma$ acts on $M$ from the left by $(g s)_e = s_{g^{-1} e}$. For every $e \in \widetilde X$ the map $M \to \mathcal{L}_{p(e)}$, $s \mapsto s_e$, is an isomorphism of groups.

For every $n \ge 0$ there are isomorphisms

$$H_n(X; \mathcal{L}) \cong H_n\bigl( C_\bullet(\widetilde X) \otimes_{\mathbb{Z}[\Gamma]} M \bigr), \qquad H^n(X; \mathcal{L}) \cong H^n\bigl( \operatorname{Hom}_{\mathbb{Z}[\Gamma]}(C_\bullet(\widetilde X), M) \bigr).$$

In the tensor product $C_n(\widetilde X)$ is a right module by $c \cdot g = g^{-1} c$. The isomorphisms are induced by isomorphisms of complexes: for a singular simplex $\sigma : \Delta^n \to X$ with first vertex $v_0$ and any lift $\tilde\sigma$ of $\sigma$ to $\widetilde X$,

- the simplex $\sigma$ with the coefficient $a \in \mathcal{L}_{\sigma(v_0)}$ goes to $\tilde\sigma \otimes s$, where $s \in M$ is the family with $s_{\tilde\sigma(v_0)} = a$;
- a $\mathbb{Z}[\Gamma]$-linear map $\varphi : C_n(\widetilde X) \to M$ goes to the cochain with the value $\varphi(\tilde\sigma)_{\tilde\sigma(v_0)} \in \mathcal{L}_{\sigma(v_0)}$ on $\sigma$.

## Expansion

Any two points of $\widetilde X$ are joined by a path, and all such paths are homotopic, so a family in $M$ is determined by its value at one point, and every value occurs. The deck transformations permute the lifts of a singular simplex simply transitively. So $C_n(\widetilde X)$ is a free $\mathbb{Z}[\Gamma]$-module with one basis element for each singular simplex of $X$, and both maps are isomorphisms in each degree. If the lift $\tilde\sigma$ is replaced by $g \tilde\sigma$, the family $s$ is replaced by $g s$, so the maps do not depend on the lifts. They commute with the boundary and the coboundary, because the value of a family at the second vertex of $\tilde\sigma$ is the transport of its value at the first vertex along the first edge. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Whitehead for the theorem of Eilenberg on homology with local coefficients and equivariant homology of the universal cover, and in the book of Davis and Kirk for the two definitions of homology with local coefficients, compare the statement and the conventions for left and right modules with them and give the places.

## Depends on

- [Local coefficient systems](../../local-coefficients.md)
- [Singular homology with local coefficients](../../homology-with-local-coefficients.md)
- [Singular cohomology with local coefficients](../../cohomology-with-local-coefficients.md)
- [Path-connected space](../../../../general-topology/connectedness/path-connected-space.md)
- [Semilocally Simply Connected Space](../../../covering-spaces-and-quotient-coverings/semilocally-simply-connected-space.md)
- [Simply connected space](../../../simply-connected-spaces/simply-connected.md)
- [Existence of universal covering spaces](../../../covering-spaces-and-quotient-coverings/exists-is-covering-map-simply-connected.md)
- [Deck transformation group](../../../deck-transformation-groups/deck-transformation-group.md)
- [Singular chain complex functor](../../singular-chain-complex-functor.md)
- [Monoid algebra and group algebra](../../../../../RepresentationTheory/representations-of-groups/representations-as-modules-over-monoid-algebras/monoid-algebra.md), for the group ring
- [CW complexes](../../../homotopy-theory/cw-complex.md), for the example

## Proof depends on

- [Exists deck smul eq](../../../deck-transformation-groups/exists-deck-smul-eq.md), for the transitive action on the fibres
- [Deck eq of smul eq](../../../deck-transformation-groups/deck-eq-of-smul-eq.md), for the free action
- [Homology with coefficients in the fibres of a universal cover is the homology of the cover](../../../covering-spaces-and-quotient-coverings/local-coefficient-homology-of-a-universal-cover.md), item 1, for the lifts of singular simplices

## Sources

- G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer-Verlag, 1978 (not read; unverified).
- J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, Graduate Studies in Mathematics 35, American Mathematical Society, 2001 (not read; unverified).

# Weighted tree augmentation and 2-edge-connectivity

Take a tree $G=(V,E)$, a finite set $L$ of links, which are unordered pairs of distinct vertices, and weights $w:L \to \mathbb{R}$. For $F \subseteq L$ put $w(F)=\sum_{\ell \in F}w(\ell)$, and let $(V, E \uplus F)$ be the multigraph whose edges are the edges of $G$ and the links of $F$. Here tree edges and links keep distinct identities and $E \uplus F$ is their disjoint union, so a link with the same endpoints as a tree edge contributes a second, parallel edge. A multigraph is *2-edge-connected* if any two of its vertices are joined by a walk and, for every edge $f$, also by a walk that does not use $f$.

**Theorem.** A set $F \subseteq L$ is an optimal set of links in the sense of the page [Weighted tree augmentation with a finite set of links](weighted-tree-augmentation-with-finitely-many-links.md) if and only if $(V, E \uplus F)$ is 2-edge-connected and $w(F) \le w(F')$ for every $F' \subseteq L$ for which $(V, E \uplus F')$ is 2-edge-connected.

## Remarks

The disjoint union is needed: with ordinary set union, on a two-vertex tree the only candidate link would cover the only cut and still leave a bridge. This is not part of the formal statement.

## Proof sketch

Each tree edge $e$ forms a 1-edge cut of $(V,E)$, and $(V,E \uplus F)$ has an edge besides $e$ across that cut exactly when some link of $F$ covers $e$. If a link is left out, the tree still connects $V$. So $(V,E \uplus F)$ is 2-edge-connected exactly when the links of $F$ cover every tree edge, that is, when $F$ is feasible. The two minimum problems then have the same feasible sets and the same weights.

## Sources

- Greg N. Frederickson, Joseph JaJa, "Approximation Algorithms for Several Graph Augmentation Problems", SIAM Journal on Computing (1981).
- Vera Traub, Rico Zenklusen, "A Better-Than-2 Approximation for Weighted Tree Augmentation", FOCS (2021), arXiv:2104.07114.

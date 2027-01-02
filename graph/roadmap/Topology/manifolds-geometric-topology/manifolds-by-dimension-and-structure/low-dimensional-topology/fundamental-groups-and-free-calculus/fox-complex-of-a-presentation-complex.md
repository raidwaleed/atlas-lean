# Fox derivatives and the universal cover of a presentation complex

Let $X$ be a set, let $(r_i)_{i \in J}$ be a family of words in the letters $x^{\pm 1}$, $x \in X$, let $G$ be the group with the presentation $\langle X \mid r_i, i \in J \rangle$, and let $\pi : F(X) \to G$ be the canonical homomorphism from the free group. The sets $X$ and $J$ may be empty or infinite. For $x \in X$ let $D_x^\pi : F(X) \to \mathbb{Z}[G]$ be the evaluated Fox derivative; it satisfies $D_x^\pi(uw) = D_x^\pi(u) + \pi(u) D_x^\pi(w)$, and $D_x^\pi(y)$ is $1$ for $y = x$ and $0$ for every other letter $y \in X$.

Let $K$ be the presentation complex: it has one vertex $v$, one oriented edge for each $x \in X$, and one $2$-cell for each $i \in J$, attached along the closed edge path that the word $r_i$ spells, with the edge of $x$ traversed backwards for $x^{-1}$. With the product in $\pi_1(K, v)$ that follows the first loop and then the second, $G$ is identified with $\pi_1(K, v)$ by sending $\pi(x)$ to the class of the edge of $x$. Let $\widetilde K \to K$ be the universal cover with the lifted cell structure, and choose a vertex $\tilde v$ of $\widetilde K$. Let $G$ act on $\widetilde K$ from the left by deck transformations, so that $g \tilde v$ is the endpoint of the lift from $\tilde v$ of a loop in the class $g$.

For $x \in X$ let $\tilde e_x$ be the lift of the edge of $x$ that starts at $\tilde v$, and for $i \in J$ let $\tilde c_i$ be the lift of the $2$-cell of $r_i$ whose boundary path, spelled by $r_i$, starts at $\tilde v$. Then the cellular chain groups of $\widetilde K$ in the degrees $0$, $1$ and $2$ are free left $\mathbb{Z}[G]$-modules with the bases $\{\tilde v\}$, $\{\tilde e_x : x \in X\}$ and $\{\tilde c_i : i \in J\}$, the other cellular chain groups are zero, and the differentials are the $\mathbb{Z}[G]$-linear maps with

$$\partial \tilde e_x = (\pi(x) - 1)\, \tilde v, \qquad \partial \tilde c_i = \sum_{x \in X} D_x^\pi(r_i)\, \tilde e_x,$$

where only finitely many terms of the sum are not zero.

## Expansion

The deck transformations permute the lifts of each cell freely and transitively, so one lift of each cell gives a basis over the group ring. The lift of the edge of $x$ from $\tilde v$ ends at $\pi(x) \tilde v$, which gives the first formula. For a word $w$ let $c(w)$ be the $1$-chain that is traversed by the lift of the path of $w$ from $\tilde v$. The lift of the path of $uw$ is the lift of the path of $u$ followed by the translate by $\pi(u)$ of the lift of the path of $w$, so $c(uw) = c(u) + \pi(u) c(w)$. As $c(x) = \tilde e_x$ for a letter $x \in X$, the coefficients of $c(w)$ are the Fox derivatives of $w$. The boundary of $\tilde c_i$ is $c(r_i)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Fox and in the volume edited by Hog-Angeloni, Metzler and Sieradski for the cellular chain complex of the universal cover of a presentation complex, compare the statement and the conventions for left and right modules with it and give the places.

## Depends on

- [Evaluated Fox derivative](../../../../../GroupTheory/group-rings/augmentation-ideals-of-group-rings/evaluated-fox-derivative.md)
- [The cellular chain complex of a CW complex](../../../../algebraic-topology/homology-cohomology/cellular-chain-complex.md)
- [CW complexes](../../../../algebraic-topology/homotopy-theory/cw-complex.md)
- [Free group](../../../../../GroupTheory/free-groups/free-group.md)
- [Monoid algebra and group algebra](../../../../../RepresentationTheory/representations-of-groups/representations-as-modules-over-monoid-algebras/monoid-algebra.md), for the group ring
- [Existence of universal covering spaces](../../../../algebraic-topology/covering-spaces-and-quotient-coverings/exists-is-covering-map-simply-connected.md)
- [Deck transformation group](../../../../algebraic-topology/deck-transformation-groups/deck-transformation-group.md)
- [Fundamental Group Mul Equiv Deck](../../../../algebraic-topology/deck-transformation-groups/fundamental-group-mul-equiv-deck.md), for the action of the fundamental group; that page uses the opposite product of loops
- [Presentation of the fundamental group of a connected CW complex](fundamental-group-of-a-cw-complex.md), for the identification of $G$ with the fundamental group

## Proof depends on

- [Characterization of the Fox derivative](../../../../../GroupTheory/group-rings/augmentation-ideals-of-group-rings/fox-derivative-characterization.md)
- [Exists deck smul eq](../../../../algebraic-topology/deck-transformation-groups/exists-deck-smul-eq.md), for the transitive action on the fibres
- [Deck eq of smul eq](../../../../algebraic-topology/deck-transformation-groups/deck-eq-of-smul-eq.md), for the free action

## Sources

- R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of Mathematics 57 (1953), 547–560 (not read; unverified).
- C. Hog-Angeloni, W. Metzler and A. J. Sieradski (editors), *Two-dimensional Homotopy and Combinatorial Group Theory*, London Mathematical Society Lecture Note Series 197, Cambridge University Press, 1993 (not read; unverified).

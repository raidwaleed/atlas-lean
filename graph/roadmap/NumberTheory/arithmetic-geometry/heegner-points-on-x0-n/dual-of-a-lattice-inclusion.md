# The isogeny of a lattice inclusion and its dual

Let $L\subseteq M$ be lattices in $\mathbb{C}$ of index $N=[M:L]$, possibly $1$. Use the Weierstrass
uniformizations to view $\mathbb{C}/L$ and $\mathbb{C}/M$ as complex elliptic curves. The map

$$q\colon \mathbb{C}/L\longrightarrow \mathbb{C}/M,\qquad z+L\longmapsto z+M$$

is an isogeny of degree $N$ with kernel $M/L$. Its dual is

$$\widehat q\colon \mathbb{C}/M\longrightarrow \mathbb{C}/L,\qquad z+M\longmapsto Nz+L.$$

Here $NM\subseteq L$, and $\widehat q$ corresponds to this inclusion under the isomorphism
$\mathbb{C}/M\simeq\mathbb{C}/NM$ given by multiplication by $N$.

## Depends on

- [Complex uniformization of elliptic curves](../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/complex-period-uniformization/uniformization-by-a-normalized-period-lattice.md), for the curves of $L$ and $M$
- [Isogenies and complex lattice maps](isogenies-and-complex-lattice-maps.md), for the maps induced by $1$ and $N$
- [Existence and uniqueness of the dual isogeny](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md), for $\widehat q$

## Proof depends on

- [Kernel of the map between quotients](../heegner-point-construction/ker-map-qid-equiv.md), for the kernel $M/L$
- [Lagrange's theorem](../../../GroupTheory/group-basics/lagrange-theorem.md), applied to cyclic subgroups of $M/L$ for $NM\subseteq L$
- [Separability in characteristic zero](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Kernel order and separable degree](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md), for the degree of $q$
- [Existence and uniqueness of the dual isogeny](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md), for the characterization by $\widehat q\circ q=[N]$

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, [Lecture 17](https://math.mit.edu/classes/18.783/2025/LectureNotes17.pdf), §17.5, pp. 6–7 (lattice inclusions, kernels and degrees), and [Lecture 20](https://math.mit.edu/classes/18.783/2025/LectureNotes20.pdf), §20.1, p. 1 (the dual via $NM\subseteq L$).

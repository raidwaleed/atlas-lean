# Isogenies and complex lattice maps

Let $L$ and $M$ be lattices in $\mathbb{C}$, each generated over $\mathbb{Z}$ by two elements linearly independent
over $\mathbb{R}$. Write $\Phi_L \colon \mathbb{C}/L \to E_L(\mathbb{C})$ and $\Phi_M \colon \mathbb{C}/M \to E_M(\mathbb{C})$
for the [Weierstrass uniformizations](../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/complex-period-uniformization/uniformization-by-a-normalized-period-lattice.md).
For each $\alpha \in \mathbb{C}$ with $\alpha L \subseteq M$ there is a unique homomorphism of elliptic curves
$\varphi_\alpha \colon E_L \to E_M$ over $\mathbb{C}$ such that

$$\varphi_\alpha(\Phi_L(z+L)) = \Phi_M(\alpha z+M) \qquad (z\in\mathbb{C}).$$

This identifies the additive group of such scalars with the group of homomorphisms $E_L\to E_M$, including the
zero map. In these coordinates the homomorphisms are exactly the holomorphic group homomorphisms of the two tori.

## Depends on

- [Complex uniformization of elliptic curves](../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/complex-period-uniformization/uniformization-by-a-normalized-period-lattice.md), for $E_L$, $E_M$ and the two maps $\Phi$
- [Isogeny of elliptic curves](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), including the zero homomorphism
- [Affine maps of complex tori](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/complex-tori-as-complex-manifolds/mul-add-map.md), with translation zero

## Proof depends on

- [Holomorphic maps of tori fixing zero come from scalars](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/complex-tori-as-complex-manifolds/exists-eq-mul-add-map-zero.md)
- [Affine maps of tori are analytic](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/complex-tori-as-complex-manifolds/cont-mdiff-mul-add-map.md)
- [Elliptic functions](../../../Analysis/special-functions/elliptic-functions/is-elliptic-function.md), for the coordinate functions
- [Pole-free elliptic functions are constant in normal form](../../../Analysis/special-functions/elliptic-functions/elliptic-functions-without-poles-are-constant.md)

## Expansion

The remaining prerequisites for algebraicity when $\alpha\ne 0$ are:

- the description of even elliptic functions for $L$ as rational functions of the Weierstrass function $\wp_L$, polynomial when there are no poles outside $L$;
- the extension of the rational coordinate map to a morphism of elliptic curves.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, [Lecture 16](https://math.mit.edu/classes/18.783/2025/LectureNotes16.pdf), §§16.1–16.2, Theorem 16.1, Corollary 16.2, Lemma 16.3(ii)–(iii) and Theorem 16.4, pp. 2–4.

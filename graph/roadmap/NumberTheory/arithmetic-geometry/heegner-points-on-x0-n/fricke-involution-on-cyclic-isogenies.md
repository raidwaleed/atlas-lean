# The Fricke involution sends a cyclic isogeny to its dual

Let $N\ge 1$ be an integer. Under the [classification of noncuspidal points](noncuspidal-points-of-x0-n.md)
of $X_0(N)(\mathbb{C})$, the Fricke involution $w_N$ induced by $\tau\mapsto -1/(N\tau)$ on the upper half-plane
takes the class of a cyclic $N$-isogeny $\varphi\colon A\to A'$ to that of its dual $\widehat\varphi\colon A'\to A$.
In terms of a complex elliptic curve $A$ and a cyclic subgroup $C\subseteq A(\mathbb{C})$ of order $N$, this reads

$$w_N[(A,C)]=[(A/C,A[N]/C)].$$

Here $A[N]$ is the kernel of multiplication by $N$ on $A(\mathbb{C})$. Its image $A[N]/C$ in $A/C$ is the
kernel of the dual of the quotient map.

## Depends on

- [Noncuspidal points of $X_0(N)$ and cyclic $N$-isogenies](noncuspidal-points-of-x0-n.md), for the correspondence and the standard pair
- [Existence and uniqueness of the dual isogeny](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md), for $\widehat\varphi$ and the relation $\widehat\varphi\circ\varphi=[N]$
- [Action of the Fricke matrix on the upper half-plane](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/coe-fricke-gl-smul.md), for $\tau\mapsto -1/(N\tau)$
- [The Fricke matrix normalizes $\Gamma_0(N)$](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/exists-fricke-gl-mul-eq.md), for the action on orbits

## Proof depends on

- [The isogeny of a lattice inclusion and its dual](dual-of-a-lattice-inclusion.md), for the lattice description of the dual
- [Isogenies and complex lattice maps](isogenies-and-complex-lattice-maps.md), for the identification of isomorphic pairs by homotheties
- [The square of the Fricke matrix](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-gl-mul-fricke-gl.md), for the involution on orbits

## Sources

- B. H. Gross and D. B. Zagier, [*Heegner points and derivatives of $L$-series*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01388809/fulltext.pdf), Invent. Math. 84 (1986), 225–320, I, §2, (2.1), p. 227, and II, §1, pp. 234–235, through the comparison after (1.2).
- A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, [Lecture 20](https://math.mit.edu/classes/18.783/2025/LectureNotes20.pdf), §20.1, p. 1 (the lattice formula for the dual).

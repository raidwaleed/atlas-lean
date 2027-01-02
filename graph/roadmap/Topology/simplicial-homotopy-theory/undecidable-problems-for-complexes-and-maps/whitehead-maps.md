# Whitehead maps and their integer multiples

Let $l>1$ be an integer, let $D^l$ be the $l$-disk, and let $\lambda,\mu:S^l\to S^l\vee S^l$ be the inclusions into the first and second sphere. For each integer $a$, let $\widehat a:S^l\to S^l$ be an effectively constructible PL map of degree $a$ fixing the wedge point, with $\widehat 1$ the identity, represented by a simplicial map between subdivisions of the sphere as a [finite simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md).

Use the decomposition

$$
S^{2l-1}=\partial(D^l\times D^l)
=(S^{l-1}\times D^l)\cup_{S^{l-1}\times S^{l-1}}(D^l\times S^{l-1}).
$$

Fix orientations of $D^l$ and $S^l$. Let $c:D^l\to S^l$ be the projection $D^l\to D^l/\partial D^l$, which contracts the [boundary](../../topological-spaces/open-and-closed-sets/boundary-of-subset.md) to one point, followed by a fixed orientation-preserving homeomorphism $D^l/\partial D^l\to S^l$ that sends this point to the wedge point, and let $\operatorname{pr}_1,\operatorname{pr}_2$ be the projections of $D^l\times D^l$ onto its two factors. The Whitehead map $w:S^{2l-1}\to S^l\vee S^l$ is the continuous map defined by $\lambda\circ c\circ\operatorname{pr}_2$ on $S^{l-1}\times D^l$ and $\mu\circ c\circ\operatorname{pr}_1$ on $D^l\times S^{l-1}$; both formulas send $S^{l-1}\times S^{l-1}$ to the wedge point. For an integer $a$, let $w_a$ be the map given by the same construction with $\lambda$ replaced by $\lambda\circ\widehat a$, so that $w_1=w$.

The map $c$ is injective on the interior of $D^l$, so it is not PL: a PL map that is constant on $\partial D^l$ is linear on some $l$-simplex that has an edge in $\partial D^l$, and so it is not injective on the interior of this simplex. PL maps are therefore chosen up to homotopy. Take a point of $S^{l-1}\times S^{l-1}$ as the base point of $S^{2l-1}$ and the wedge point as the base point of $S^l\vee S^l$. Let $W_2(a):S^{2l-1}\to S^l\vee S^l$ be a based PL map in the [based homotopy class](../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group-based-sphere-maps.md) of $w_a$, given by a simplicial map between subdivisions that is computed from $l$ and $a$. Define

$$
W(a)=(\operatorname{id}\vee\operatorname{id})\circ W_2(a):S^{2l-1}\to S^l.
$$

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Boundary of a subset](../../topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Effective degree and homotopy classification for sphere maps](sphere-degree-theorem.md)
- [Based homotopy classes of maps of spheres and homotopy groups](../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group-based-sphere-maps.md)

## Proof depends on

None.

## Expansion

- Prove that the degree representatives $\widehat a$ can be chosen to fix the point to which $c$ contracts the boundary (not covered in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).
- Prove that there is an effectively constructible PL map $c':D^l\to S^l$ that sends $\partial D^l$ to the wedge point and induces a map of degree one from $D^l/\partial D^l$ to $S^l$. For example, map a simplex inside $D^l$ onto the facet of $S^l$ opposite the wedge point, preserving orientations, and map a triangulated collar between this simplex and $\partial D^l$ to the cone from the wedge point over the boundary of that facet, so that $\partial D^l$ goes to the wedge point (that the construction has an effective PL version is stated without proof in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).
- Prove that the boundary-gluing construction of $w$ with $c'$ in place of $c$ gives an effectively constructible PL map in the based homotopy class of $w$ (stated without proof in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).
- Prove that replacing $\lambda$ by $\lambda\circ\widehat a$ in this construction with $c'$ gives an effectively constructible PL map in the based homotopy class of $w_a$, which can serve as $W_2(a)$ (stated without proof in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), read as [arXiv:2008.00492v2](https://arxiv.org/abs/2008.00492v2): Section 2, Construction of $W_2(a)$; Section 1, Theorem 1.6(a) for $W(a)$.

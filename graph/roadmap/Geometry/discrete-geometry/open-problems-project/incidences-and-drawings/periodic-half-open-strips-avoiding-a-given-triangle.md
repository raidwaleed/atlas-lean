# Periodic half-open strips avoiding a given triangle

Fix a nondegenerate triangle $T$ in the Euclidean plane. Let $h$ be its smallest altitude length and $\alpha$ its smallest interior angle. A copy of $T$ is its image under a rigid motion of the plane, including a possible reflection.

For an integer $m\ge2$ colour the whole plane by

$$
\chi_m(x,y)=\lfloor y/h\rfloor\bmod m,
$$

using residues in $\{0,\ldots,m-1\}$. Thus strip $k\in\mathbb Z$ consists of the points with $kh\le y\lt(k+1)h$. No copy of $T$ has three vertices of the same colour in either of these cases:

1. $m\ge3$ and $\sin\alpha\ge 1/(m-1)$.
2. $m=2$ and $T$ is equilateral.

In particular, if all three angles are at least $30^\circ$, this gives a three-colouring avoiding monochromatic copies of $T$. For smaller minimum angles the first condition gives a construction with more than three colours. It does not decide the [three-colour question for arbitrary triangles](avoiding-monochromatic-copies-of-a-fixed-triangle.md).

## Depends on

- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md)
- [Height above the opposite face](../../../euclidean-geometry/metric-simplices/altitudes-and-heights-of-simplices/height.md)
- [The interval test for the integer floor](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/the-interval-test-for-the-integer-floor/statement.md)

## Proof depends on

- [Projection width and a connected pair of short sides](projection-width-and-a-connected-pair-of-short-sides.md)
- [Exact preservation of extended distances](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md)
- [The cosine rule for three points](../../../euclidean-geometry/triangle-geometry/sides-and-angles/sine-and-cosine-rules-for-triangles/cosine-rule.md)
- [The three vertex angles sum to a straight angle](../../../euclidean-geometry/triangle-geometry/sides-and-angles/triangle-angle-sums/interior-angle-sum.md)
- [Sine is strictly increasing on its principal half-period](../../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arcsine/sine-is-strictly-increasing-on-its-principal-half-period.md)
- [Parallelogram law for a seminorm induced by a Hermitian form](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/parallelogram-law-for-induced-seminorms.md)

## Expansion

- Compare the strict gap between points of distinct same-colour strips with the two shorter sides.
- For two colours and an equilateral triangle, bound the sum of the two edge vectors from a vertex alone in its strip.

## Related topics

- [Euclidean Ramsey configurations](../../../../Combinatorics/ramsey-theory/structural-ramsey/is-euclidean-ramsey.md)

## Sources

- O. Aichholzer and D. Perz, *Triangles in the colored Euclidean plane*, 35th European Workshop on Computational Geometry (EuroCG 2019), extended abstract 10, Section 3, Theorem 3.1, p. 10:6 (not read; unverified), with Lemma 2.2, pp. 10:3–10:4 (not read; unverified), for the first case with $3\le m\le6$.
- P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer and E. G. Straus, *Euclidean Ramsey theorems. I*, Journal of Combinatorial Theory, Series A 14 (1973), 341–363, Section I, p. 342 (not read; unverified), for the equilateral case.
- The general statement for all $m\ge3$ under the sine condition and the proof of both cases are derived here.

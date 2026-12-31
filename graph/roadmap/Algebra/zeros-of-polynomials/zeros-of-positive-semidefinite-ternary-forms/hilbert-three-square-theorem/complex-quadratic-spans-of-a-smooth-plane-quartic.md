# Complex quadratic spans of a smooth plane quartic

Let $f$ be a complex homogeneous ternary quartic with smooth projective curve $Q$. Write $K=\mathcal O_Q(1)$ and $J$ for the Jacobian of $Q$. The complex subspaces

$$
U=\operatorname{span}_{\mathbb C}\{p,q,r\},\qquad f=p^2+q^2+r^2,
$$

where $p,q,r$ are homogeneous quadratics, correspond bijectively to $J(\mathbb C)[2]\setminus\{0\}$.

For such a space $U$, evaluation gives a morphism from $Q$ onto a smooth conic $D\subset\mathbb P(U^*)$. Pull back the degree-one line bundle on $D\simeq\mathbb P^1$ to obtain $L$. The corresponding class is $L\otimes K^{-1}$. Conversely, given a nontrivial two-torsion class $\eta$, take $L=K\otimes\eta$. For any basis $s,t$ of $H^0(Q,L)$ lift $s^2,st,t^2$ to plane quadratics using $L^{\otimes 2}\simeq K^{\otimes 2}$. Their span is $U$. If $f$ is real, this correspondence respects conjugation.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- The complex Jacobian is identified on points with the group of degree-zero line bundle classes under tensor product. Two-torsion means that the tensor square is trivial.
- The point of $\mathbb P(U^*)$ at $P\in Q$ is the evaluation functional on $U$ up to scalar. A pencil is a two-dimensional space of sections; it has no base point if its sections never vanish simultaneously.

## Proof depends on

- [Genus of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md), for the genus of the smooth plane quartic, which is three.
- A smooth plane quartic is irreducible by Bézout. Adjunction gives canonical bundle $K$. Restriction identifies linear forms with sections of $K$ and plane quadratics with sections of $K^{\otimes 2}$.
- [Degree two pencils and the canonical immersion](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/degree-two-pencils-and-the-canonical-immersion.md), in both directions.
- [Coherent cohomology on projective varieties](../../../../AlgebraicGeometry/birational-geometry/standard-results-of-coherent-cohomology.md), for Riemann–Roch and Serre duality: $h^0(M)-h^0(K\otimes M^{-1})=\deg M-2$ on this curve.
- A degree-zero line bundle with a nonzero section is trivial. A pencil spanned by two distinct linearly equivalent effective divisors of degree two with disjoint support gives a degree-two map to the projective line.
- The map $[s:t]\mapsto[s^2:st:t^2]$ identifies the projective line with a smooth conic. Its hyperplane bundle has degree two. Every smooth complex plane conic has this form after a linear change of coordinates.
- Unique factorization in the polynomial ring over $\mathbb C$ and diagonalization of nondegenerate complex quadratic forms.

## Expansion

Check the equivalence by complex span against the source. Smoothness excludes a common zero of $p,q,r$. Pulling back the conic hyperplane bundle gives $K^{\otimes2}$. Exclude $L\simeq K$, since the three products of two linear forms would satisfy the conic equation on the whole plane. Conversely use Riemann–Roch at $L$ and $L(-P)$ to obtain a pencil without base points. For the lifts $A,B,C$, show $AC-B^2$ is a nonzero multiple of $f$: an identity $AC=B^2$ on the plane would force a pencil of linear forms. Check that both constructions are independent of the bases.

## Sources

- Victoria Powers, Bruce Reznick, Claus Scheiderer and Frank Sottile, *A new approach to Hilbert’s theorem on ternary quartics*, C. R. Acad. Sci. Paris, Ser. I 339 (2004), 617–620, DOI 10.1016/j.crma.2004.09.014 (not read; unverified), for the complex correspondence.

The argument is derived here.

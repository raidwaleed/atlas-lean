# Three-square representations of a smooth nonnegative quartic

Let $f\in\mathbb R[x,y,z]$ be homogeneous of degree four and nonnegative on $\mathbb R^3$. Suppose the projective plane curve $Q$ defined by $f=0$ is smooth over $\mathbb C$: at each nonzero complex zero of $f$, at least one first partial derivative is nonzero.

Consider triples of real homogeneous quadratic forms $(p,q,r)$ satisfying the polynomial identity

$$
f=p^2+q^2+r^2.
$$

Two triples are equivalent when they span the same subspace of complex quadratic forms. Let $J$ be the Jacobian of $Q$ and $J(\mathbb R)^0$ the connected component of the identity in its real points with their real Lie group topology.

The equivalence classes correspond bijectively to the eight points $u\in J(\mathbb R)$ with $2u=0$ and $u\notin J(\mathbb R)^0$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Jacobian of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md), for the Jacobian over the reals.
- The real points have a group law and a topology. The condition $2u=0$ means $u+u$ is the identity.

## Proof depends on

- [Genus of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md), for the genus of the smooth plane quartic, which is three.
- [Complex quadratic spans of a smooth plane quartic](complex-quadratic-spans-of-a-smooth-plane-quartic.md)
- [The real conic of a quadratic span](the-real-conic-of-a-quadratic-span.md)
- [Doubling on the other coset of a torus](doubling-on-the-other-coset-of-a-torus.md)
- The boundary map from conjugation-invariant divisor classes to the real Brauer group detects the sign in a real representation. On the real Jacobian its kernel is the identity component (§3).
- The real Jacobian has two components and the identity component is a product of three circles (§3).
- A differentiable nonnegative function has zero derivative at any zero. The real Brauer obstruction of an invariant line bundle class vanishes exactly when the class has a real line bundle representative.

## Expansion

A nonzero real zero of $f$ would be singular by nonnegativity, so the quartic has no real projective point. Check the real Jacobian and obstruction statements against the sources in this case. Under the complex correspondence a real triple gives an invariant span. The conic sign test selects exactly the classes outside the kernel of the obstruction. Apply the doubling count with $h=0$ and $g=3$ to the other component; equivalence by complex span counts each class just once.

## Sources

- Victoria Powers, Bruce Reznick, Claus Scheiderer and Frank Sottile, [*A new approach to Hilbert’s theorem on ternary quartics*](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.09.014.pdf), *C. R. Acad. Sci. Paris, Ser. I* 339 (2004), 617–620, §1, equation (1), equivalence by linear span and Theorem 1.1, p. 618; §2, Proposition 2.1, pp. 618–619; §3, the sign test and the count, pp. 619–620.
- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), version 6.10 (11 November 2024), Exercise 6-1, p. 159, for the singularity test.
- Mathlib, [`connectedComponent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L495-L496 "connectedComponent") for the connected component.

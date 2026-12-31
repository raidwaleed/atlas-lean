# The real conic of a quadratic span

Let $f$ be a real nonnegative homogeneous ternary quartic. Let $Q$ be its projective curve over $\mathbb R$ and suppose that $Q_{\mathbb C}$ is smooth. Take a nonzero $\eta\in J(\mathbb R)[2]$ for its Jacobian $J$, viewed as a conjugation-invariant complex line bundle class on $Q_{\mathbb C}$. Let $U$ be its complex quadratic span and $D$ the conic traced out by evaluation on the complex curve. Then $U$ has a basis of real quadratics and $D$ is defined over $\mathbb R$ in those coordinates.

In a suitable real basis $p,q,r$ of the real part of $U$ there is a signed expression

$$
f=\epsilon_1 p^2+\epsilon_2 q^2+\epsilon_3 r^2,\qquad \epsilon_i\in\{1,-1\}.
$$

The following are equivalent:

1. $U$ comes from a sum of three real squares of quadratics.
2. $D(\mathbb R)$ is empty.
3. The class $\eta$ is not represented by a line bundle over $\mathbb R$ on $Q$.

## Depends on

- [Complex quadratic spans of a smooth plane quartic](complex-quadratic-spans-of-a-smooth-plane-quartic.md)
- [Jacobian of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md), for the Jacobian over the reals.
- The real part of $U$ consists of the quadratics fixed by conjugation. An invariant class need not have a representative over the reals.

## Proof depends on

- A conjugation-stable complex subspace is the complexification of its real part. The equation of a smooth plane conic is unique up to scalar.
- A nondegenerate real quadratic form is diagonalizable with coefficients $\pm1$ after rescaling. Its projective zero set is empty exactly when it is definite.
- A real point on a smooth real conic gives a degree-one line bundle on it. Conversely a real basis of a pencil without base points gives a morphism over the reals to the projective line.
- Global sections commute with extension from $\mathbb R$ to $\mathbb C$. Two real line bundles on a geometrically integral projective curve that become isomorphic over $\mathbb C$ are isomorphic over $\mathbb R$, by applying this fact to their quotient.

## Expansion

Check the direction of the obstruction against the source. Normalize the conic equation by requiring that substitution of the chosen quadratics give $f$. Uniqueness makes the normalized equation real. Nonnegativity excludes negative definiteness. A real point of the conic gives descent of $L$ by pullback. Conversely, if $L=\mathcal O_Q(1)\otimes\eta$ descends, form the conic using products of a real basis of sections. Distinguish a real point of this conic from a real point of the quartic.

## Sources

- Victoria Powers, Bruce Reznick, Claus Scheiderer and Frank Sottile, *A new approach to Hilbert’s theorem on ternary quartics*, C. R. Acad. Sci. Paris, Ser. I 339 (2004), 617–620, DOI 10.1016/j.crma.2004.09.014 (not read; unverified), for the real sign test.

The argument is derived here.

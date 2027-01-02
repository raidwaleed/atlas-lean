# Plane curves of zero equi-affine curvature

Let $L \gt 0$ and let $x : [0, L] \to \mathbb{R}^2$ be a curve of class $C^3$ with $\det(\dot x(t), \ddot x(t)) = 1$ for every $t$. So the curvature does not vanish, and $t$ is the equi-affine arc length. Then $\dddot x(t)$ is a multiple of $\dot x(t)$, and the **equi-affine curvature** $\mu(t)$ is defined by

$$\dddot x(t) = -\mu(t)\, \dot x(t).$$

Every plane curve of class $C^4$ on an interval of positive length whose velocity and curvature vanish nowhere has a parametrization $x$ by its equi-affine arc length that is of class $C^3$ with $\det(\dot x, \ddot x) = 1$, if necessary after its direction is reversed.

**Theorem.** The following are equivalent:

1. $\mu(t) = 0$ for every $t$;
2. $x$ is an arc of a parabola;
3. $x$ is a critical point of the equi-affine arc length, that is, for every smooth $y : [0, L] \to \mathbb{R}^2$ that vanishes near $0$ and near $L$, the derivative at $\varepsilon = 0$ of

    $$\int_0^L \bigl|\det(\dot x + \varepsilon \dot y,\, \ddot x + \varepsilon \ddot y)\bigr|^{1/3}\, dt$$

    is $0$.

Curves with property 3 are the equi-affine geodesics.

The same equivalence holds for a curve of class $C^3$ with $\det(\dot x, \ddot x) = 1$ on an arbitrary interval of positive length, for example for a whole parabola. In item 3, $y$ then vanishes outside a compact subinterval of the interior, and the integral is taken over this subinterval. This follows from the theorem on the compact subintervals, since two polynomials that agree on an interval of positive length are equal.

See [Equi Affine Length](equi-affine-length.md) for the equi-affine arc length.

## Depends on

- [Equi Affine Length](equi-affine-length.md), for the equi-affine arc length

## Proof depends on

None.

## Proof sketch

Derived here. Let $z(u)$ be a curve of class $C^4$ with $\det(\dot z, \ddot z) \ne 0$. Reversing the direction changes the sign of this determinant, so let it be positive. Then the equi-affine arc length $\sigma(u) = \int_{u_0}^u \det(\dot z(s), \ddot z(s))^{1/3}\, ds$ from a fixed parameter $u_0$ is of class $C^3$ with positive derivative, $x = z \circ \sigma^{-1}$ is of class $C^3$, and $\det(\dot x, \ddot x) = \det(\dot z, \ddot z)/\dot\sigma^3 = 1$.

For the theorem, differentiating $\det(\dot x, \ddot x) = 1$ gives $\det(\dot x, \dddot x) = 0$, so $\dddot x$ is a multiple of $\dot x$. If $\mu = 0$, then $x$ is a polynomial of degree two in $t$ with linearly independent $\dot x$ and $\ddot x$, which is an arc of a parabola. Conversely, a parabola has a quadratic parametrization $z(u)$ with constant $\det(\dot z, \ddot z) \ne 0$, so $u$ is an affine function of the equi-affine arc length, and $\dddot x = 0$. The derivative in item 3 is

$$\frac13 \int_0^L \bigl(\det(\dot y, \ddot x) + \det(\dot x, \ddot y)\bigr)\, dt = \frac23 \int_0^L \det(\dot y, \ddot x)\, dt = -\frac23 \int_0^L \det(y, \dddot x)\, dt = \frac23 \int_0^L \mu \det(y, \dot x)\, dt,$$

by two integrations by parts. It is $0$ for all $y$ if and only if $\mu = 0$, since $\mu$ is continuous and $\dot x$ has no zero.

## Expansion

- Compare property 3 above with the notion of a geodesic in Theorem 1 of the source.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Theorem 1, after Griffiths (1983).
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).

The form of the theorem and the proof are derived here.

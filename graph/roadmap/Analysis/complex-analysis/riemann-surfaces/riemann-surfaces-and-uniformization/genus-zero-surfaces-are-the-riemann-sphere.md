# A compact connected Riemann surface has genus zero if and only if it is biholomorphic to the Riemann sphere

Let $X$ be a compact connected Riemann surface, that is, a nonempty compact connected Hausdorff space with a holomorphic atlas modelled on $\mathbb C$. Let $\widehat{\mathbb C} = \mathbb C \cup \{\infty\}$ be the Riemann sphere: the one-point compactification of $\mathbb C$ with the two charts $z \mapsto z$ on $\mathbb C$ and $z \mapsto 1/z$ on $\widehat{\mathbb C} \setminus \{0\}$, where $1/\infty = 0$.

The genus of $X$ is $0$ if and only if there is a bijection $f : X \to \widehat{\mathbb C}$ such that $f$ and $f^{-1}$ are holomorphic.

## Expansion

*If $X$ is biholomorphic to $\widehat{\mathbb C}$.* Then $X$ is homeomorphic to the one-point compactification of $\mathbb C$, and so to the unit sphere $S^2$ of $\mathbb R^3$. A compact Riemann surface that is homeomorphic to $S^2$ has genus $0$.

*If $X$ has genus $0$.* Then $X$ is homeomorphic to $S^2$. Fix a point $p \in X$ and let $Y = X \setminus \{p\}$. The sphere $S^2$ without a point is homeomorphic to $\mathbb C$, so $Y$ is simply connected and locally path-connected.

*Step 1: a harmonic function with a pole.* Fix a chart $\varphi_x$ at each point $x$ of $X$, write $\varphi = \varphi_p$, and put $z_0 = \varphi(p)$. There is a function $u : X \to \mathbb R$ such that $u \circ \varphi_x^{-1}$ is harmonic at $\varphi_x(x)$ for every $x \in Y$, and $u(\varphi^{-1}(z)) = \operatorname{Re}(1/(z - z_0)) + h(z)$ for all $z \ne z_0$ near $z_0$, with $h$ harmonic at $z_0$. Every point of $Y$ therefore has an open neighbourhood $D \subseteq Y$ that a chart maps onto a disc and on which $u$ is the real part of a holomorphic function, and $D$ can be chosen inside any given neighbourhood of the point. Two holomorphic functions on $D$ with the same real part differ by a constant, since a disc is simply connected.

*Step 2: $u$ is the real part of a holomorphic function $F$ on $Y$.* Let $Z = Y \times \mathbb R$ as a set. For an open set $V \subseteq Y$ and a holomorphic function $g$ on $V$ with $\operatorname{Re} g = u$ on $V$ let $N(V, g) = \{(y, \operatorname{Im} g(y)) : y \in V\}$. These sets cover $Z$, because an imaginary constant can be added to $g$. If $(y, s)$ lies in $N(V, g)$ and in $N(V', g')$, then $g(y) = g'(y)$, and by Step 1 the functions $g$ and $g'$ agree in a neighbourhood $W \subseteq V \cap V'$ of $y$, so $(y, s) \in N(W, g) \subseteq N(V, g) \cap N(V', g')$. Hence the sets $N(V, g)$ are the basis of a topology on $Z$, and the projection $q : Z \to Y$, $q(y, s) = y$, maps each $N(V, g)$ homeomorphically onto $V$. For $D$ as in Step 1 and a holomorphic function $g$ on $D$ with $\operatorname{Re} g = u$, the set $q^{-1}(D)$ is the disjoint union of the open sets $N(D, g + it)$, $t \in \mathbb R$. So $q$ is a covering map.

The space $Z$ is locally homeomorphic to $Y$ and so locally connected. Let $Z_0$ be a connected component of $Z$. The restriction of $q$ to $Z_0$ is a covering map, and it is a homeomorphism onto $Y$, because $Y$ is simply connected and locally path-connected. Its inverse has the form $y \mapsto (y, v(y))$. Put $F = u + iv$ on $Y$. If $(y, v(y)) \in N(V, g)$, then by continuity $(y', v(y')) \in N(V, g)$ for all $y'$ near $y$, that is, $F = g$ near $y$. So $F$ is holomorphic on $Y$, and $\operatorname{Re} F = u$.

*Step 3: $F$ has a simple pole at $p$.* On a small disc $\Delta$ with centre $z_0$ there is a holomorphic function $H$ with $\operatorname{Re} H = h$. On $\Delta \setminus \{z_0\}$ the holomorphic function $F \circ \varphi^{-1} - 1/(z - z_0) - H$ has real part $0$, so it is locally constant, and it is constant, since $\Delta \setminus \{z_0\}$ is connected. Let $C$ be this constant, so that $F(\varphi^{-1}(z)) = 1/(z - z_0) + H(z) + C$ on $\Delta \setminus \{z_0\}$.

*Step 4: the biholomorphic map.* Put $f = F$ on $Y$ and $f(p) = \infty$. The map $f : X \to \widehat{\mathbb C}$ is holomorphic on $Y$. Near $z_0$ the function

$$
\frac{1}{f(\varphi^{-1}(z))} = \frac{z - z_0}{1 + (z - z_0)(H(z) + C)}
$$

is holomorphic with a simple zero at $z_0$, so $f$ is holomorphic at $p$ too, with multiplicity $1$. The fibre of $f$ over $\infty$ is $\{p\}$. The degree of $f$ is the sum of the multiplicities over any point of $\widehat{\mathbb C}$, so it is $1$, and a holomorphic map of degree $1$ between compact connected Riemann surfaces is biholomorphic.

This is the proof, and it is not part of the statement.

- Source-check: look in Forster's book for the theorem on compact Riemann surfaces of genus zero, compare the statement with it and give the place.

## Depends on

- [Genus of a compact Riemann surface](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Atlas eq](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/atlas-eq.md), for the two charts of the Riemann sphere

## Proof depends on

- [A compact Riemann surface has genus zero iff it is a sphere](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus-eq-zero-iff-homeo.md), in both directions
- [The one-point compactification of a real vector space as a sphere](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-framed-bordism/one-point-vector-space-sphere.md), for $\mathbb C$ as a real vector space of dimension $2$
- [Harmonic functions with a prescribed simple pole on a compact connected Riemann surface](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/pluriharmonic-functions-on-compact-complex-manif/harmonic-function-with-a-prescribed-simple-pole.md), for $c = 1$
- [Harmonic functions on simply connected domains are real parts](../../../potential-theory/exists-differentiable-on-re-eq-of-harmon.md), for discs
- [Dom Restrict connected Component](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/dom-restrict-connected-component.md), for the restriction of $q$ to $Z_0$
- [Is Homeomorph of locally Path Connected Space](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/is-homeomorph-of-locally-path-connected.md), for the covering $Z_0 \to Y$
- [The degree is the fibre degree over any point](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/degree-eq-fiber-degree.md)
- [Degree one and biholomorphisms](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/multiplicity-and-ramification-of-holomorphic-map/degree-eq-one-iff.md)

## Sources

- O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981 (not read; unverified).

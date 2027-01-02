# Every compact connected Riemann surface has a nonconstant meromorphic function

Let $X$ be a compact connected Riemann surface, that is, a nonempty compact connected Hausdorff space with a holomorphic atlas modelled on $\mathbb C$. Let $\widehat{\mathbb C} = \mathbb C \cup \{\infty\}$ be the Riemann sphere, with the two charts $z \mapsto z$ on $\mathbb C$ and $z \mapsto 1/z$ on $\widehat{\mathbb C} \setminus \{0\}$, where $1/\infty = 0$. A meromorphic function on $X$ is a holomorphic map $X \to \widehat{\mathbb C}$ that is not constant with value $\infty$.

For any two distinct points $p$ and $q$ of $X$ there is a meromorphic function $f$ on $X$ with $f(p) = \infty$ and $f(q) = 0$.

In particular $X$ has a nonconstant meromorphic function, since $X$ has more than one point: it contains a nonempty open set that is homeomorphic to an open subset of $\mathbb C$.

## Expansion

*Step 1: two harmonic functions.* Fix a chart $\varphi_x$ at each point $x$ of $X$. There is a function $u : X \to \mathbb R$ such that $u \circ \varphi_x^{-1}$ is harmonic at $\varphi_x(x)$ for every $x \ne p$, and $u(\varphi_p^{-1}(z)) = \operatorname{Re}(1/(z - \varphi_p(p))) + h(z)$ for all $z \ne \varphi_p(p)$ near $\varphi_p(p)$, with $h$ harmonic at $\varphi_p(p)$. Let $v : X \to \mathbb R$ be such a function for the point $q$ in place of $p$. If $\varphi : W \to \mathbb C$ is a chart of the atlas and $x \in W$ with $x \ne p$, then $u \circ \varphi^{-1}$ is harmonic at $\varphi(x)$, because near $\varphi(x)$ it is the composition of $u \circ \varphi_x^{-1}$ with the holomorphic map $\varphi_x \circ \varphi^{-1}$. The same holds for $v$ if $x \ne q$.

*Step 2: their complex gradients.* For a chart $\varphi : W \to \mathbb C$ and $z = s + it \in \varphi(W \setminus \{p\})$ let

$$
U_\varphi(z) = \frac{\partial (u \circ \varphi^{-1})}{\partial s}(z) - i \, \frac{\partial (u \circ \varphi^{-1})}{\partial t}(z) ,
$$

and define $V_\varphi$ on $\varphi(W \setminus \{q\})$ in the same way with $v$. These functions are holomorphic. The number $U_\varphi(z)$ is the only complex number $a$ such that the real derivative of $u \circ \varphi^{-1}$ at $z$ is $\zeta \mapsto \operatorname{Re}(a \zeta)$. So the chain rule gives, for two charts $\varphi$ and $\psi$ and $\tau = \varphi \circ \psi^{-1}$,

$$
U_\psi(w) = U_\varphi(\tau(w)) \, \tau'(w) , \qquad V_\psi(w) = V_\varphi(\tau(w)) \, \tau'(w)
$$

at the points where both sides are defined, and $\tau'(w) \ne 0$. For the real part of a holomorphic function $g$ the number $a$ is $g'(z)$. So $U_{\varphi_p}(z) + (z - \varphi_p(p))^{-2}$ extends to a holomorphic function near $\varphi_p(p)$, namely $\partial h / \partial s - i \, \partial h / \partial t$. Hence $U_{\varphi_p}$ has a pole of order $2$ at $\varphi_p(p)$, and $V_{\varphi_q}$ has a pole of order $2$ at $\varphi_q(q)$.

*Step 3: the zeros of $V$ are isolated.* The set $X \setminus \{q\}$ is connected. For if it is the union of two disjoint open sets $G$ and $G'$, then a small punctured coordinate disc around $q$, which is connected, lies in one of them, say in $G$. Then $G \cup \{q\}$ and $G'$ are disjoint open sets with union $X$, so $G'$ is empty.

Let $A$ be the set of the points $x \in X \setminus \{q\}$ such that $V_\varphi$ vanishes in a neighbourhood of $\varphi(x)$ for a chart $\varphi$ at $x$. By Step 2 this does not depend on the chart. The set $A$ is open. It is closed in $X \setminus \{q\}$: if $x \in X \setminus \{q\}$ is in the closure of $A$, then $V_\varphi$ vanishes on a nonempty open subset of a disc with centre $\varphi(x)$ on which it is holomorphic, so it vanishes on this disc by the identity theorem. Points close to $q$ are not in $A$, since $V_{\varphi_q}$ has a pole at $\varphi_q(q)$. So $A$ is empty, and the zeros of $V_\varphi$ are isolated for every chart $\varphi$.

*Step 4: the quotient.* Let $S$ be the set that consists of $p$, of $q$ and of the points $x \in X \setminus \{q\}$ with $V_\varphi(\varphi(x)) = 0$ for a chart $\varphi$ at $x$. By Steps 2 and 3 every point of $X$ has a neighbourhood that contains no point of $S$ except possibly this point itself. For $x \notin S$ put

$$
f(x) = \frac{U_\varphi(\varphi(x))}{V_\varphi(\varphi(x))}
$$

with a chart $\varphi$ at $x$. By Step 2 the value does not depend on the chart, and $f$ is holomorphic on $X \setminus S$. Let $x \in S$. In a chart $\varphi$ at $x$ the function $f$ is the quotient of two functions that are holomorphic or have a pole at $\varphi(x)$, and the denominator is not identically $0$ near $\varphi(x)$. So $f$ is bounded near $x$, and then it extends holomorphically to $x$, or $1/f$ extends holomorphically to $x$ with value $0$. With these values, $\infty$ in the second case, $f$ is a holomorphic map $X \to \widehat{\mathbb C}$.

At $p$ the numerator has a pole of order $2$ and the denominator is holomorphic, so $f(p) = \infty$. At $q$ the numerator is holomorphic and the denominator has a pole of order $2$, so $f(q) = 0$.

This is the proof, and it is not part of the statement.

- Source-check: look in Forster's book for the existence of nonconstant meromorphic functions on compact Riemann surfaces, compare the statement with it and give the place.

## Depends on

- [Atlas eq](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/atlas-eq.md), for the two charts of the Riemann sphere

## Proof depends on

- [Harmonic functions with a prescribed simple pole on a compact connected Riemann surface](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/pluriharmonic-functions-on-compact-complex-manif/harmonic-function-with-a-prescribed-simple-pole.md), for $c = 1$ at $p$ and at $q$
- [Harmonic functions composed with holomorphic maps are harmonic](../../../potential-theory/comp-analytic-at.md)
- [Analyticity of the complex gradient of a harmonic function](../../../potential-theory/harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md)
- [Identity theorem for analytic functions](../../cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)

## Sources

- O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981 (not read; unverified).

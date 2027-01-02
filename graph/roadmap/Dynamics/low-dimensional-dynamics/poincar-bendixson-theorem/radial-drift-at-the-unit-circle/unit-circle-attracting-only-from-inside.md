# A periodic unit circle that attracts only from the inside

Consider the real planar system

$$x'=y+(x^2+y^2-1)^2x,\qquad y'=-x+(x^2+y^2-1)^2y,$$

and write $r=\sqrt{x^2+y^2}$ for the distance of a point $(x,y)$ to the origin. A solution on an interval of times is a curve in the plane whose derivative at every time of the interval is given by the right-hand side; at an endpoint that belongs to the interval the derivative is one-sided, and on an interval reduced to one point there is no condition. For a real number $\varphi_0$, a curve $\gamma$ on such an interval is said to turn clockwise with phase $\varphi_0$ when

$$
\gamma(t)=\bigl(r(\gamma(t))\cos(\varphi_0-t),\ r(\gamma(t))\sin(\varphi_0-t)\bigr)
$$

for every $t$ in the interval.

1. The curve $t\mapsto(\sin t,\cos t)$, $t\in\mathbb R$, is a [nonconstant periodic solution](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md), and its image is the [unit circle](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md).
2. The right-hand side vanishes at the origin.
3. Let $p_0$ be a point with $0<r(p_0)<1$. There is a solution on $[0,\infty)$ that starts at $p_0$ at time $0$. Along every such solution $\gamma$, the radius $r(\gamma(t))$ is strictly increasing, $r(\gamma(t))\to1$ as $t\to\infty$, and $\gamma$ turns clockwise with some phase $\varphi_0$.
4. Let $p_0$ be a point with $r(p_0)>1$. For every $T\ge0$ and every solution $\gamma$ on $[0,T]$ that starts at $p_0$ at time $0$, the radius $r(\gamma(t))$ is strictly increasing on $[0,T]$, and $\gamma$ turns clockwise with some phase $\varphi_0$. For every real number $R$ there are $T\ge0$ and a solution on $[0,T]$ that starts at $p_0$ at time $0$ and has radius greater than $R$ at time $T$.

See [Maximal solutions outside the unit circle for two planar systems with radial drift](unbounded-radius-outside-the-unit-circle.md) for the maximal solutions that start outside the circle, and [A periodic unit circle that repels on both sides](unit-circle-repelling-on-both-sides.md) for the system with the first power of $x^2+y^2-1$.

## Remarks

The distance of a point $p$ to the circle is $|r(p)-1|$. The solutions of item 3 therefore spiral outward toward the circle, clockwise, and their distance to it tends to zero. In this sense the circle is a limit cycle that is approached from the inside.

By item 4, for a point $p_0$ outside the circle, however close to it, there is a solution that starts at $p_0$ and reaches a radius greater than $2$, hence a distance greater than $1$ to the circle. The circle is therefore not an asymptotically stable cycle.

These remarks are not part of the formal statement.

## Proof sketch

Along a solution that does not pass through the origin, differentiating $r^2=x^2+y^2$ gives $\dot r=r(r^2-1)^2$, while the tangential part of the field has angular velocity $-1$.

- Inside the circle, for a solution on $[0,\infty)$, the increasing radius cannot have a limit less than $1$ as $t\to\infty$, since its derivative would then stay bounded away from zero; this uses the [mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md).
- The right-hand side of the radial equation is locally Lipschitz. By the [Gronwall inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md), solutions that meet at a time agree near it in both time directions, so a solution that starts neither at the origin nor on the circle reaches neither of them in finite time.
- A maximal solution that stays bounded in forward time [does not end at a finite time](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md). This gives the solutions for all $t\ge0$ inside the circle. Outside, a maximal solution with bounded radius would be defined for all $t\ge0$ and its increasing radius would have a finite limit above $1$, which the argument used inside excludes; so the radius exceeds every bound.
- The solutions of item 3 stay in the annulus $r(p_0)\le r\le1$, where the field has no zero, so the [Poincaré–Bendixson theorem](../poincare-bendixson.md) applies to them. It says nothing about the maximal solutions that start outside the circle, whose radius is not bounded.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.4, Example 8.4.2, pp. 374–375 and Figure 8.11, p. 375; the convention for a limit cycle is on pp. 373–374. Pinned Mathlib gives the [sine derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L331 "Real.hasDerivAt_sin") and [cosine derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L372 "Real.hasDerivAt_cos").

## Related topics

- [Quintic normal form of the Hopf bifurcation and its bistable window](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/noise-driven-multistability/quintic-normal-form-of-the-hopf-bifurcation.md): at the fold parameters $\lambda=2$, $\beta=-1$, its radial field is $-r(r^2-1)^2$, the time reverse of this radial equation. Its forward unit circle attracts from outside rather than inside.

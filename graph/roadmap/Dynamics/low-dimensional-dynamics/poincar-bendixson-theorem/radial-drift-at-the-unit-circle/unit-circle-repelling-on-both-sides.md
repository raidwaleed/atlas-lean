# A periodic unit circle that repels on both sides

Consider the real planar system

$$x'=y+(x^2+y^2-1)x,\qquad y'=-x+(x^2+y^2-1)y,$$

and write $r=\sqrt{x^2+y^2}$ for the distance of a point $(x,y)$ to the origin. A solution on an interval of times is a curve in the plane whose derivative at every time of the interval is given by the right-hand side; at an endpoint that belongs to the interval the derivative is one-sided, and on an interval reduced to one point there is no condition. For a real number $\varphi_0$, a curve $\gamma$ on such an interval is said to turn clockwise with phase $\varphi_0$ when

$$
\gamma(t)=\bigl(r(\gamma(t))\cos(\varphi_0-t),\ r(\gamma(t))\sin(\varphi_0-t)\bigr)
$$

for every $t$ in the interval.

1. The curve $t\mapsto(\sin t,\cos t)$, $t\in\mathbb R$, is a [nonconstant periodic solution](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md), and its image is the [unit circle](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md).
2. The right-hand side vanishes at the origin.
3. Let $p_0$ be a point with $0<r(p_0)<1$. There is a solution on $[0,\infty)$ that starts at $p_0$ at time $0$. Along every such solution $\gamma$, the radius $r(\gamma(t))$ is strictly decreasing, $\gamma(t)\to(0,0)$ as $t\to\infty$, and $\gamma$ turns clockwise with some phase $\varphi_0$.
4. Let $p_0$ be a point with $r(p_0)>1$. For every $T\ge0$ and every solution $\gamma$ on $[0,T]$ that starts at $p_0$ at time $0$, the radius $r(\gamma(t))$ is strictly increasing on $[0,T]$, and $\gamma$ turns clockwise with some phase $\varphi_0$. For every real number $R$ there are $T\ge0$ and a solution on $[0,T]$ that starts at $p_0$ at time $0$ and has radius greater than $R$ at time $T$.

See [Maximal solutions outside the unit circle for two planar systems with radial drift](unbounded-radius-outside-the-unit-circle.md) for the maximal solutions that start outside the circle, and [A periodic unit circle that attracts only from the inside](unit-circle-attracting-only-from-inside.md) for the system with the square of $x^2+y^2-1$.

## Remarks

The distance of a point $p$ to the circle is $|r(p)-1|$. Along the solutions of items 3 and 4 it is strictly increasing: the circle repels on both sides, and the solutions of item 3 spiral toward the origin. In reversed time the radius satisfies $\dot r=-r(r^2-1)$ and tends to $1$ from every positive initial value. In this sense the circle is a repelling limit cycle.

Changing the radial factor from a square to its first power changes the behavior inside the circle, while the motion on the circle itself is unchanged.

These remarks are not part of the formal statement.

## Proof sketch

Along a solution that does not pass through the origin, $\dot r=r(r^2-1)$, and the angular velocity is $-1$. The radius strictly decreases between zero and one and strictly increases above one.

- For a solution on $[0,\infty)$, the radius has no positive limit inside the circle and no finite limit outside it as $t\to\infty$: $|\dot r|$ would then stay bounded away from zero, which the [mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) excludes.
- The right-hand side of the radial equation is locally Lipschitz. By the [Gronwall inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md), solutions that meet at a time agree near it in both time directions, so a solution that starts neither at the origin nor on the circle reaches neither of them in finite time.
- A maximal solution that stays bounded in forward time [does not end at a finite time](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md). This gives the solutions for all $t\ge0$ inside the circle. Outside, a maximal solution with bounded radius would be defined for all $t\ge0$ and its increasing radius would have a finite limit, which the first point excludes; so the radius exceeds every bound.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.4, Example 8.4.2, discussion following Figure 8.11, p. 375. Compare Example 8.4.5, p. 377, which instead considers the divergence on a region with a hole.

## Related topics

- [A periodic unit circle that attracts only from the inside](unit-circle-attracting-only-from-inside.md): squaring the radial factor preserves the same orbit but reverses the direction of radial drift inside it.
- [Quintic normal form of the Hopf bifurcation and its bistable window](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/noise-driven-multistability/quintic-normal-form-of-the-hopf-bifurcation.md): its cubic comparison at $\lambda=1$, $\beta=-1$ gives instability of the positive equilibrium of $r'=r^3-r$. This page also identifies the interior limit and the growth of the radius outside the circle.

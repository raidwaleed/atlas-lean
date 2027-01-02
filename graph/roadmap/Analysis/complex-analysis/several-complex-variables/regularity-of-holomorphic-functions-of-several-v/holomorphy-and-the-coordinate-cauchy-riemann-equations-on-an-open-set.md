# Holomorphy and the coordinate Cauchy–Riemann equations on an open set

Let $U\subseteq\mathbb C^n$ be open and $f:U\to\mathbb C$. Then $f$ is holomorphic on $U$ if and only if $f$ is continuously differentiable in the underlying real variables on $U$ and, at every point of $U$, all $n$ barred coordinate derivatives vanish. In coordinates $z_j=x_j+iy_j$ these equations are

$$\frac{\partial f}{\partial\bar z_j}=\frac12\left(\frac{\partial f}{\partial x_j}+i\frac{\partial f}{\partial y_j}\right)=0\qquad (1\le j\le n).$$

The real differentiability requirement is part of the test; the display is not a claim about arbitrary functions whose coordinate partial derivatives happen to exist.

## Remarks

Holomorphy on the open set means complex [Fréchet differentiability](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) at every point. The [$C^1$ condition](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) is over $\mathbb R$ on $U$, not a condition at the boundary. A barred coordinate derivative is the [barred directional derivative](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md) along the corresponding coordinate basis vector $e_j$.

## Proof sketch

A holomorphic function on $U$ [has a continuous first derivative](cont-diff-on-one-of-differentiable-on-pi.md), hence also a continuous real derivative after restriction of scalars. Its derivative $A$ at each point is complex-linear, so $A(ie_j)=iA(e_j)$ and every displayed sum vanishes.

Conversely fix a point and let $A$ be the real derivative there. The coordinate equations give $A(ie_j)=iA(e_j)$ for all $j$. This commutation with $i$ also holds on $ie_j$, since both sides there equal $-A(e_j)$. It therefore holds on the real span of the $e_j$ and $ie_j$, which is all of $\mathbb C^n$. Real linearity now gives [complex linearity](../../../../Algebra/modules/linear-map.md). The very same first-order approximation, with the same remainder, makes $A$ a complex derivative. Applying this at each point gives holomorphy on $U$.

## Related topics

- [Cauchy–Riemann criterion for complex differentiability](../hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): the pointwise sufficient condition there is for a function of one complex variable. Here every coordinate is tested, and the open-set equivalence also gives real continuous differentiability in the forward direction.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=15), v4.5 (December 9, 2026), §1.1, the coordinate Wirtinger operators and the alternative definition preceding Proposition 1.1.3, printed p. 15. The proposition gives smoothness of holomorphic functions and explains the regularity in that characterization.
- Pinned Physlib, [Cauchy–Riemann in coordinates](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Mathematics/Calculus/Wirtinger/Coordinate.lean#L480-L490), `Physlib.Wirtinger.differentiableAt_complex_iff_dWirtingerAntiCoord_eq_zero`: the pointwise equivalence uses real differentiability at the point, not a $C^1$ hypothesis on an open set.

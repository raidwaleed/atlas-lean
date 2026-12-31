# Energy and angular momentum of a planar Kepler arc

On a collision-free [planar Kepler arc](../is-planar-kepler-arc.md) with parameter $\mu>0$, write the position as $(x,y)$, the velocity as $(v_x,v_y)$ and the radius as $r=\sqrt{x^2+y^2}$. Both the specific energy $E$ and the signed specific angular momentum $h$ are constant throughout the arc:

$$
E=\frac{v_x^2+v_y^2}{2}-\frac{\mu}{r},\qquad h=xv_y-yv_x.
$$

The sign of $h$ uses the chosen orientation of the plane. No sign condition on either invariant is required.

## Remarks

Here $h$ is the [signed component along the normal](../cross-spatial-state-dot-product-normal.md) of the cross product of position and velocity, in a positively oriented frame.

## Proof sketch

The proof uses the real [chain rule](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) for the reciprocal radius, and the [mean value theorem](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for constancy on each closed subinterval.

## Sources

- M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo, [*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*](https://arxiv.org/pdf/1508.02243v1#page=2), arXiv:1508.02243v1, published in *J. Guidance, Control, and Dynamics* 39 (2016), 1734–1743, §2, p. 2, (1)–(3) and the conservation statements between them, in coordinates in the orbit plane.
- L. Xie, Y. Zhang and J. Xu, [*Hohmann Transfer via Constrained Optimization*](https://arxiv.org/pdf/1712.01512v1#page=3), arXiv:1712.01512v1, published in *Frontiers of Information Technology & Electronic Engineering* 19 (2018), 1444–1458, §II, p. 3, (1), for the signed transverse component and energy at the two endpoints.

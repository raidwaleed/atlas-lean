# Plate equation for a stationary action with an integrable integrand

Let $\Omega\subseteq\mathbb R^2$ and $I\subseteq\mathbb R$ be sets, such as a bounded planar region and a finite time interval, and let $U$ be the interior of $\Omega\times I$ in space-time. Let $u(x,t)$ be a real transverse displacement and $f(x,t)$ a real load, both defined on $\mathbb R^2\times\mathbb R$, with $u$ smooth ($C^\infty$) and $f$ continuous on $U$. For constant bending coefficients $\alpha,\beta\in\mathbb R$, consider the unit-mass action

$$S[u]=\frac12\int_I\!\int_\Omega\left(u_t^2-\alpha\sum_{i,j=1}^2 u_{x_i x_j}^2-\beta(\Delta u)^2+2fu\right)dx\,dt.$$

Here $(u_{x_ix_j})$ is the [Hessian matrix](../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md) in $x$ at fixed $t$, with derivatives along the coordinates, and $\Delta u=u_{x_1x_1}+u_{x_2x_2}$ is its trace; a derivative that does not exist counts as $0$. Where $u$ is smooth, in particular on $U$, $\Delta u$ is the [Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md) of $u$ in $x$. The integrals over $\Omega$ and $I$, and integrability on $\Omega\times I$, are meant for Lebesgue measure restricted to the set, also when the set is not measurable. The action sums over ordered pairs, so the two mixed Hessian entries are both counted.

Suppose that the integrand of $S[u]$ is integrable on $\Omega\times I$ and that $u$ is stationary: for every smooth $\varphi:\mathbb R^2\times\mathbb R\to\mathbb R$ with compact support contained in $U$, the function $\varepsilon\mapsto S[u+\varepsilon\varphi]$ has derivative $0$ at $\varepsilon=0$. Then at every point of $U$

$$u_{tt}+(\alpha+\beta)\Delta^2 u=f,$$

where $\Delta^2 u=\Delta(\Delta u)$.

## Remarks

The page [Two curvature terms in the action of a vibrating plate](two-curvature-terms-in-the-action-of-a-vibrating-plate.md) has the same equation for a smooth displacement on a bounded region over a finite time interval, without the hypothesis that the integrand is integrable on the product. This is not part of the formal statement.

## Proof sketch

Differentiate the squared norms of the scalar velocity, Hessian matrix and scalar Laplacian in a test direction $\varphi$, by [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md). One [integration by parts](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md) in time and two in space move the derivatives off $\varphi$. Commute the [mixed derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) of the smooth displacement, so that both fourth-order bulk terms are bi-Laplacians. If the continuous interior residual $f-u_{tt}-(\alpha+\beta)\Delta^2u$ had strict sign at a point, the square of a smooth cutoff equal to one there and supported in a small neighborhood would detect it; such a cutoff exists by [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=332), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.2, Example 10.5.6, action (10.5.35), equation (10.5.36) and the boundary-condition observation after (10.5.37), p. 322; §10.4.5, (10.4.31), p. 316, for variation with second spatial derivatives.

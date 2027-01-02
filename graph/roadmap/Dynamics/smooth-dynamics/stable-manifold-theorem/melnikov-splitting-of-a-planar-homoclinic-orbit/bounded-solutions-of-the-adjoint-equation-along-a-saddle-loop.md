# Bounded solutions of the adjoint equation along a planar saddle loop

Let $U\subseteq\mathbb R^2$ be open, let $f\colon U\to\mathbb R^2$ be smooth, and let $p\in U$ with $f(p)=0$ be such that $Df(p)$ has eigenvalues $\lambda_s<0<\lambda_u$. Let $\gamma\colon\mathbb R\to U$ be a nonconstant solution of $\gamma'=f(\gamma)$ with $\gamma(s)\to p$ as $s\to\infty$ and as $s\to-\infty$. Put $F=f\circ\gamma$, $A=Df\circ\gamma$, $J(x,y)=(-y,x)$ and

$$
w(s)=\exp\!\left(-\int_0^s\operatorname{div} f(\gamma(r))\,dr\right),\qquad \psi(s)=w(s)JF(s).
$$

The function $\psi$ solves the adjoint equation $z'=-A(s)^{\mathsf T}z$. For a solution $z\colon\mathbb R\to\mathbb R^2$ of this equation the following are equivalent.

1. $z$ is bounded on $[0,\infty)$.
2. $z$ is bounded on $(-\infty,0]$.
3. $z=c\,\psi$ for some $c\in\mathbb R$.

So the solutions that are bounded on $\mathbb R$ form the line spanned by $\psi$.

## Depends on

- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Divergence](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Decay of the weighted normal along a planar saddle loop](decay-of-the-weighted-normal-along-a-saddle-loop.md)
- [Trace identity for the planar determinant](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-identity-for-the-planar-determinant.md)
- [Uniqueness for homogeneous linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for the derivative of the weight $w$

## Related results

- [Decaying data for the homoclinic variational equation and its adjoint](decaying-data-for-the-variational-equation-and-its-adjoint.md), the dimensions of the spaces of decaying solutions

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §13.3, pp. 336–337 (not read; unverified): background, for the weight.
- The statement in this form and its proof are derived here.

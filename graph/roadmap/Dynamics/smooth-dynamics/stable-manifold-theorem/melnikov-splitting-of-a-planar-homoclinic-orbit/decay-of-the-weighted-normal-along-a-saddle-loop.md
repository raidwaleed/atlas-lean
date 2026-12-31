# Decay of the weighted normal along a planar saddle loop

Let $U\subseteq\mathbb R^2$ be open, let $f\colon U\to\mathbb R^2$ be smooth, and let $p\in U$ with $f(p)=0$ be such that $Df(p)$ has eigenvalues $\lambda_s<0<\lambda_u$. Let $\gamma\colon\mathbb R\to U$ be a nonconstant solution of $\gamma'=f(\gamma)$ with $\gamma(s)\to p$ as $s\to\infty$ and as $s\to-\infty$. Put $F=f\circ\gamma$, $A=Df\circ\gamma$, $J(x,y)=(-y,x)$ and

$$
w(s)=\exp\!\left(-\int_0^s\operatorname{div} f(\gamma(r))\,dr\right),\qquad \psi(s)=w(s)JF(s).
$$

Write $\|\cdot\|$ for the Euclidean norm. Then $\psi$ has no zero, and

$$
\frac{d}{ds}\log\|\psi(s)\|\to-\lambda_u\quad(s\to\infty),\qquad \frac{d}{ds}\log\|\psi(s)\|\to-\lambda_s\quad(s\to-\infty).
$$

So for any $0<\alpha<\lambda_u$ and $0<\beta<-\lambda_s$ there is a constant $C$ such that for $t\ge0$,

$$
\|\psi(t)\|\le Ce^{-\alpha t},\qquad\|\psi(-t)\|\le Ce^{-\beta t}.
$$

## Depends on

- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Divergence](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md), with the forcing $g=0$, for the smooth charts of the local stable and unstable curves of the saddle $p$ and their tangents at $p$
- [Local stable and unstable sets at a hyperbolic fixed point](../stable-unstable-manifolds-exist.md), for the definition of these curves by orbits
- [Uniqueness for homogeneous linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), as $F$ solves $F'=AF$ and so has no zero
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for the derivative of the weight $w$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §13.3, pp. 336–337 (not read; unverified): background, for the weight.
- The statement in this form and its proof are derived here.

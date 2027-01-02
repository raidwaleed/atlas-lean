# Nonexistence of a nonzero finite-mass backward quadratic profile

Let $F:\mathbb R\to\mathbb R$ be nonnegative and $C^1$, with
$\int_{\mathbb R}F(\xi)\,d\xi<\infty$.
If there is a real constant $C$ such that

$$
F(\xi)F'(\xi)-\tfrac13\xi F(\xi)=C\qquad(\xi\in\mathbb R),
$$

then $F$ vanishes identically.

In particular, the only nonnegative $C^2$ profile of finite mass for which
$u(x,t)=t^{-1/3}F(xt^{-1/3})$ solves

$$
u_t=-(u u_x)_x\qquad(x\in\mathbb R,\ t>0)
$$

classically is $F=0$. Neither symmetry nor a flux condition at infinity is assumed.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with $p=1$ and Lebesgue measure

## Proof depends on

- [Moving-edge weak formulation for the quadratic similarity cap](moving-edge-weak-formulation-for-the-quadratic-similarity-cap.md), for the first integral applied to $-F$ on the whole line
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

Separate the reduction for a $C^2$ profile from the finite-mass
obstruction for a continuously differentiable one. In the latter, allow both signs
of the integration constant and profiles with zeros.

## Sources

The first-order obstruction and the backward nonexistence result are derived here.

- For the backward equation: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Chapter 3, Problems 11 and 15, printed pp. 124–125 (not read; unverified).

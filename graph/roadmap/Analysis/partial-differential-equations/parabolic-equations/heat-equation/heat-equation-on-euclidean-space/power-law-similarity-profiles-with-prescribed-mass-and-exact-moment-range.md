# Power-law similarity profiles with prescribed mass and exact moment range

Let $m$ be real with $m>-2$ and $m\ne0$, put $a=1/(m+2)$, and fix $C>0$.
On the line, the substitution $u(x,t)=t^{-a}F(\xi)$ with $\xi=xt^{-a}$ reduces
$u_t=(u^m u_x)_x$ for $t>0$ to

$$
(F^mF')'=-a(\xi F)'
$$

wherever the profile $F$ is positive and twice continuously differentiable.
Write $s_+=\max\{s,0\}$ and define

$$
F_C(\xi)=
\begin{cases}
\left(C-\frac{ma}{2}\xi^2\right)_+^{1/m}, & m>0,\\
\left(C+\frac{|m|a}{2}\xi^2\right)^{1/m}, & -2\lt m\lt0.
\end{cases}
$$

For $m>0$ take the positive part before raising to the power $1/m$. Then $F_C$ is positive exactly on
$I_C=(-\xi_0,\xi_0)$ with $\xi_0=\sqrt{2C/(ma)}$, and zero elsewhere. For $-2\lt m\lt0$ it is positive
on $I_C=\mathbb R$.

On $I_C$ the restriction of $F_C$ is the unique even positive $C^2$ solution of the profile equation
with $F(0)=C^{1/m}$. It satisfies $F_C^m F_C'=-a\xi F_C$ there.

The mass and the absolute moments are Lebesgue integrals. With $K_m=\int_{\mathbb R}F_1(z)\,dz$,

$$
0\lt K_m\lt\infty,\qquad
\int_{\mathbb R}F_C(\xi)\,d\xi=K_m C^{1/m+1/2}.
$$

Every prescribed mass $M>0$ selects exactly one $C>0$ in this family. The mass increases strictly with
$C$ for $m>0$ and decreases strictly for $-2\lt m\lt0$.
For real $q\ge0$ put $A_q(C)=\int_{\mathbb R}|\xi|^q F_C(\xi)\,d\xi$, with weight one for $q=0$.
All these moments are finite for $m>0$. For $-2\lt m\lt0$ they are finite exactly when $q\lt-1-2/m$,
with logarithmic divergence at equality.

## Depends on

- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), on positive bases and at zero for positive exponents
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for integrability with $p=1$

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for constancy on an interval
- [Real power with a product exponent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md)
- [Limit comparison test for improper integrals](../../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-integral-limit-comparison-test.md)
- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134),
  University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, recorded access 11 December 2026),
  Problems to Chapter 3, Problem 11, printed p. 124 (not read; unverified),
  for the equation and finite-mass similarity problem, and Appendix 3.B, Example 3.B.1, p. 116 (not read; unverified), for the linear heat substitution.
- J. L. Vázquez, *The mathematical theories of diffusion: nonlinear and fractional diffusion*, Lecture Notes in Math. 2186 (2017), 205–278.
  In arXiv:1706.08241v1, §4.4, (4.6), p. 25 (not read; unverified), for the porous-medium profile, and §5.1, p. 33 (not read; unverified),
  for fast diffusion with $-1\lt m\lt0$. In these two regimes the diffusion potential uses the power $m+1$ of $u$,
  whereas $m$ is the exponent in the coefficient $u^m$.
- The coefficient $ma/2$, the range $-2\lt m\le-1$, uniqueness in the even positive class, and the mass and moment laws are derived here.

# Linear growth along dilation characteristics

For $(x,t)\in\mathbb R^2$, let $u$ satisfy $u_t+x u_x=u$. The characteristics are $x=se^t$ for $s\in\mathbb R$, and the general real $C^1$ solution is

$$
 u(x,t)=e^t F(xe^{-t}),\qquad F\in C^1(\mathbb R).
$$

With initial values $u(x,0)=x^2$ on $\mathbb R$, this gives $u(x,t)=x^2e^{-t}$.

## Remarks

Here a [characteristic](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md) is the space-time curve $t\mapsto(x(t),t)$ with $x'(t)$ equal to the transport coefficient.

## Proof sketch

The [product rule](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md) differentiates the integrating factor times the transported solution. By the [chain rule](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), on a characteristic, the value $v(t)=u(se^t,t)$ satisfies $v'=v$. As [the exponential is equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md), both the characteristic and the transported amplitude are scalar multiples of $e^t$. The initial values of $x$ and $v$ [fix the constants](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md) in these two scalar linear equations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.5, Definition 2.1.2(b) and Example 2.1.5, p. 30; §2.1.4, (2.1.6)–(2.1.7), p. 29.

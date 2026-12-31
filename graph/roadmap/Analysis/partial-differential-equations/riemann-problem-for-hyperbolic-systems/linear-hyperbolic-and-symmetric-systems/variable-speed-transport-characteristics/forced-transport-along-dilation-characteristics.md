# Forced linear transport along dilation characteristics

On the whole $(x,t)$-plane, consider $u_t+x u_x=xt$. Along a characteristic $x=se^t$ the spatial label is $s=xe^{-t}$. The general real $C^1$ solution is

$$
 u(x,t)=x(t-1)+F(xe^{-t}),\qquad F\in C^1(\mathbb R).
$$

For the initial condition $u(x,0)=0$ on $\mathbb R$, the solution is $u(x,t)=x(t-1+e^{-t})$.

## Remarks

Here a [characteristic](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md) is the space-time curve $t\mapsto(x(t),t)$ with $x'(t)$ equal to the transport coefficient.

## Proof sketch

By the [chain rule](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), the derivative of $u(se^t,t)$ equals $ste^t$. Restrict the [complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) to real arguments to differentiate the dilation $se^t$. The scalar initial-value problem $x'=x$, $x(0)=s$, [has only the stated characteristic](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md).

By the [product rule](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md), $s(t-1)e^t$ is a primitive of $ste^t$. Subtracting the primitive leaves [a constant](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md) on each characteristic.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.4, characteristic equations (2.1.6)–(2.1.7), p. 29, and Example 2.1.4, p. 30.

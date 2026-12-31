# Recovering a regular solution from its left boundary residual and amplitude

For a regular Sturm–Liouville equation on $[a,b]$ at a real parameter $E$, fix a real angle $\alpha$. Write $w_y=py'$ and set

$$
A(y)=y(a)\sin\alpha+w_y(a)\cos\alpha,\qquad R(y)=y(a)\cos\alpha-w_y(a)\sin\alpha.
$$

There are unique real solutions $u,v$ whose states $(y,w_y)$ at $a$ are respectively $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$. Every complex solution $y$ is recovered on the whole closed interval by

$$y=A(y)u+R(y)v.$$

In particular a solution satisfying just the left boundary condition $R(y)=0$ is zero if and only if its amplitude $A(y)$ vanishes.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the left condition only.
- [Real sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-sine.md)
- [Real cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-cosine.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Variation of constants for time-varying linear systems](../../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): the compact interval conclusion with zero input.
- [Sum of squares of real sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/sine-cosine-squares.md)

## Sources

- The result is derived here.

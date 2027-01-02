# Radial waves in dimensions $n$ and $n+2$

Let $n\ge1$ be an integer, $c>0$, and $I$ an open time interval. Suppose a real $C^3$ profile $u(r,t)$ for $r>0$ and $t\in I$ solves the radial wave equation in dimension $n$:

$$u_{tt}=c^2\left(u_{rr}+\frac{n-1}{r}u_r\right).$$

Then $v(r,t)=u_r(r,t)/r$ solves the radial wave equation in dimension $n+2$ with the same speed:

$$v_{tt}=c^2\left(v_{rr}+\frac{n+1}{r}v_r\right)\qquad(r>0,\ t\in I).$$

Both equations concern the open region away from the center; no regularity at $r=0$ is asserted.

## Proof sketch

Since $u$ has three continuous derivatives, $v$ has two. Mixed partial derivatives commute, by the local form of [Clairaut's theorem](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) near each point with $r>0$ and $t\in I$, so $v_{tt}=r^{-1}\partial_r u_{tt}$. Differentiating the equation for $u$ in $r$ gives

$$c^{-2}v_{tt}=\frac{u_{rrr}}r+\frac{(n-1)u_{rr}}{r^2}-\frac{(n-1)u_r}{r^3}.$$

On the other hand $v_r=u_{rr}/r-u_r/r^2$ and $v_{rr}=u_{rrr}/r-2u_{rr}/r^2+2u_r/r^3$. So $v_{rr}+(n+1)v_r/r$ is the same expression.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=63), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3, Problems to Section 2.3, Problem 14(a), (2.3.26), p. 53. The dimension change is posed as an exercise in this part. The calculation above gives the radial identity away from zero.

## Related topics

- [Spherical mean formulas for wave propagators in odd dimensions](wave-propagators-in-odd-dimensions.md): spherical-mean formulas for the Cauchy propagators in odd dimensions instead differentiate in the time parameter.

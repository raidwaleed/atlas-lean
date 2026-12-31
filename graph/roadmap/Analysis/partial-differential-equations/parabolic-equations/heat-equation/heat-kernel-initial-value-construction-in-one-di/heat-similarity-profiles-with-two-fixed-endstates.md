# Heat similarity profiles with two fixed endstates

Let $u$ be a real classical solution of $u_t=u_{xx}$ on the whole line for $t>0$. Suppose it is self-similar with real amplitude exponent $\beta$: for every $s>0$,

$$u(x,t)=s^\beta u(sx,s^2t).$$

Suppose also that the limits at $x\to-\infty$ and $x\to+\infty$ are finite, different from each other, and independent of $t$. Then $\beta=0$. Writing $\xi=x/\sqrt t$ and $\phi(\xi)=u(\xi,1)$, the profile satisfies

$$\phi''(\xi)=-\tfrac12\xi\phi'(\xi),\qquad \phi(\xi)=A\operatorname{erf}(\xi/2)+B$$

for real constants $A\ne0$ and $B$.

## Remarks

The [parabolic rescaling](../fick-diffusion/scaled-sol.md) multiplies space by $s$ and time by $s^2$; the hypothesis additionally permits an amplitude factor. For unit diffusivity and positive time the [profile variable](../fick-diffusion/sim-var.md) is $\xi=x/\sqrt t$. The real [error function](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/erf.md) is the normalized primitive of the Gaussian.

## Proof sketch

Taking spatial limits in the scaling relation first forces $\beta=0$, since at least one fixed endstate is nonzero. At fixed position and at fixed time, differentiate the profile through the similarity variable by the [chain rule](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) to obtain the scalar ODE.

For the resulting profile ODE, its first derivative solves a scalar linear equation; the Gaussian derivative with the same initial value is its [unique solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md).

[Integrating](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) $\phi^{\prime}(\xi)=C e^{-\xi^2/4}$ from zero gives the displayed affine error-function profile; distinct limits rule out a constant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=126), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.B, Example 3.B.1, Condition 3.B.1 and (3.B.5), p. 116. Condition 3.B.1 says the spatial limits are finite and unequal; the next sentence selects zero amplitude exponent. Here the two limits are explicitly taken as fixed in time. Equation (3.B.5) gives the profile equation and its integral. The normalization of the intervening display (3.B.4) is addressed in the description.

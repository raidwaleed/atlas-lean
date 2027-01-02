# Exact remainder for a CMG null-space increment

Let $H$ be the momentum of $m\ge 4$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. Fix real angles $\delta$ modulo $2\pi$ and a unit vector $u\in\mathbb R^3$. Let $C=DH(\delta)$ have rank $r$ and let the columns of $N\in\mathbb R^{m\times(m-r)}$ be any basis of $\ker C$.

At $\delta$ write $a_i=u^\top\hat h_i(\delta_i)$ and $b_i=u^\top t_i$ for the projections of the unit spin and torque axes of rotor $i$. Let $Q$ be the Hessian of $\Phi(\alpha)=u^\top H(\delta+N\alpha)$ at zero. For every $\alpha\in\mathbb R^{m-r}$, with $v=N\alpha$, the exact remainder is

$$
\begin{aligned}
&\Phi(\alpha)-\Phi(0)-\tfrac12\alpha^\top Q\alpha\\
&\quad=h_0\sum_{i=1}^m\left[
a_i\left(\cos v_i-1+\tfrac12 v_i^2\right)+b_i(\sin v_i-v_i)
\right].
\end{aligned}
$$

## Depends on

- [Projected CMG momentum in null-space coordinates](projected-momentum-in-null-space-coordinates.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)

## Proof depends on

- [Hessian of projected CMG momentum in null-space coordinates](projected-momentum-hessian.md)
- [Sine of a complex sum](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sine-of-a-complex-sum.md)
- [Cosine of a complex sum](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-sum.md)

## Expansion

Check the finite rotation of each spin axis from its angle at $\delta$. Verify cancellation of the summed linear term and identify the quadratic term for arbitrary $v=N\alpha$.

## Sources

The identity is derived here using the single-gimbal rotation convention.

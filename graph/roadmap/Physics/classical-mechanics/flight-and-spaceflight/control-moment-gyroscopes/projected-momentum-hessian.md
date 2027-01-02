# Hessian of projected CMG momentum in null-space coordinates

Let $H$ be the momentum of $m\ge 4$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. At fixed angles $\delta$ in real coordinates modulo $2\pi$, let $C=DH(\delta)$ have rank $r$ and let the columns of $N\in\mathbb R^{m\times(m-r)}$ be any basis of $\ker C$.

For a unit vector $u\in\mathbb R^3$ put $a_i=u^\top\hat h_i(\delta_i)$, where $\hat h_i(\delta_i)$ is the unit spin axis of rotor $i$. The function $\Phi(\alpha)=u^\top H(\delta+N\alpha)$ on $\mathbb R^{m-r}$ has zero first derivative at the origin. Its Hessian there is

$$
Q=N^\top\operatorname{diag}(-h_0a_1,\ldots,-h_0a_m)N.
$$

## Depends on

- [Projected CMG momentum in null-space coordinates](projected-momentum-in-null-space-coordinates.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)

## Proof depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Expansion

Check that the linear term vanishes for every basis of the kernel. Compute the mixed second derivatives in the coordinates given by $N$, including their signs and the factor $h_0$.

## Sources

The derivative formulas are derived here using the single-gimbal momentum and angle conventions.

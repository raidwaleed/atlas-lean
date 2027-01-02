# Projected CMG momentum in null-space coordinates

Consider $m\ge 4$ single-gimbal control moment gyroscopes (CMGs) with common rotor momentum magnitude $h_0>0$. Use real angle coordinates modulo $2\pi$. For angles $\theta\in\mathbb R^m$ the unit spin axis of rotor $i$ is $\hat h_i(\theta_i)$ and the cluster momentum is

$$
H(\theta)=h_0\sum_{i=1}^m\hat h_i(\theta_i).
$$

Fix angles $\delta$ and a unit direction $u\in\mathbb R^3$. Let $C=DH(\delta)$ be the torque Jacobian of rank $r$. Choose any matrix $N\in\mathbb R^{m\times(m-r)}$ whose columns form a basis of $\ker C$. The basis need not be orthonormal.

For $\alpha\in\mathbb R^{m-r}$ the straight increment is $v=N\alpha$, measured in real coordinates before reduction modulo $2\pi$. The **projected momentum in null-space coordinates** is the function

$$
\Phi(\alpha)=u^\top H(\delta+N\alpha).
$$

The null space is taken at $\delta$ and the matrix $N$ is held fixed as $\alpha$ varies.

## Depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

The momentum and angle conventions are those of the linked ATLAS page on single-gimbal dynamics.

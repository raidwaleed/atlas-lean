# Simultaneous rate and residual damping limits

Fix a configuration of $m\ge 3$ [single-gimbal control moment gyroscopes](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md) with common
rotor momentum magnitude $h_0>0$. For rotor $i$, let $g_i,h_i\in\mathbb R^3$ be its
perpendicular unit gimbal and spin axes, and let $t_i=g_i\times h_i$. Write
$C=h_0[t_1\;\cdots\;t_m]$ for the torque Jacobian. For a unit vector $u\in\mathbb R^3$
define the [projection deficit](cmg-projection-deficit.md) and its minimum by

$$
D(u)=h_0^2\sum_{i=1}^m\bigl(1-(u^\top g_i)^2-(u^\top h_i)^2\bigr),\qquad
D_*=\min_{\|u\|_2=1}D(u).
$$

Let $\sigma_1\ge\sigma_2\ge\sigma_3\ge 0$ be the three [singular values](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md) of $C^\top$,
including repeated and zero values. For a fixed $\lambda>0$ and each command
$\tau\in\mathbb R^3$, the gimbal rate and torque residual are

$$
w=C^\top(CC^\top+\lambda I_3)^{-1}\tau,\qquad e=\tau-Cw,
$$

where $I_3$ is the identity matrix of size three. Then $D_*=\sigma_3^2$ and

$$
\max_{\tau\ne 0}\frac{\|e\|_2}{\|\tau\|_2}=\frac{\lambda}{D_*+\lambda},\qquad
\|w\|_2\le\frac{\|\tau\|_2}{2\sqrt{\lambda}}.
$$

Given $K>0$ and $0\le\rho<1$, the bounds $\|w\|_2\le K\|\tau\|_2$ and
$\|e\|_2\le\rho\|\tau\|_2$ hold together for every command if and only if

$$
\max_{1\le j\le 3}\left(\frac{\sigma_j}{K}-\sigma_j^2\right)
\le\lambda\le\frac{\rho D_*}{1-\rho}.
$$

Only positive damping is allowed. When $D_*=0$, the residual retains the entire
component of $\tau$ in $\ker C^\top$ and no positive damping meets both limits.

In the convention of [Damped least-squares inverse kinematics near singularities](../../robot-kinematics/damped-least-squares-inverse-kinematics-near-singularities.md),
the damping parameter is $\sqrt{\lambda}$.

## Proof sketch

By [Projection deficit and the torque Jacobian](projection-deficit-and-torque-jacobian.md),
$D(u)=\|C^\top u\|_2^2$ for every unit vector $u$, and its minimum is $\sigma_3^2$; see
[Attainable projection deficits of a CMG cluster](attainable-projection-deficits.md).

Take a basis $u_1,u_2,u_3$ and the coefficients $b_j$ as in [Modal gains of the damped torque inverse](modal-gains-of-the-damped-torque-inverse.md).
By that page and [Parseval’s identity](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md),
$\|e\|_2^2$ and $\|w\|_2^2$ are the sums of $b_j^2$ times the squares of

$$
\frac{\lambda}{\sigma_j^2+\lambda}\qquad\text{and}\qquad\frac{\sigma_j}{\sigma_j^2+\lambda},
$$

and $\|\tau\|_2^2$ is the sum of the $b_j^2$. So each bound holds for every command if and only if it holds
for $\tau=u_1,u_2,u_3$. The largest factor of the residual is the one with $j=3$, which gives the maximum.
The rate bound follows from $\sigma_j^2+\lambda\ge2\sigma_j\sqrt\lambda$.

The bound with $K$ says that $\sigma_j\le K(\sigma_j^2+\lambda)$ for $j=1,2,3$, and the bound with $\rho$ says
that $\lambda\le\rho(D_*+\lambda)$. Dividing the first by $K>0$ and solving the second with $1-\rho>0$ gives the two
inequalities for $\lambda$. If $D_*=0$, the second one is $\lambda\le0$. If $C^\top y=0$, then $y^\top e=y^\top\tau-(C^\top y)^\top w=y^\top\tau$.

## Sources

The joint damping criterion is derived here. The linked single-gimbal and damped
least-squares pages give the Jacobian and damping conventions. The underlying works
are credited only for those conventions (not read; unverified).

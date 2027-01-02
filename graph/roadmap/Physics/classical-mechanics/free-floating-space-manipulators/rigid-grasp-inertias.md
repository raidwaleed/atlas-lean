# Inertias for a rigid satellite grasp

At the instant of capture, use parallel axes aligned with the inertial frame and list the linear part of a twist first. Let $r_t,r_e\in\mathbb R^3$ be the target's centre of mass and the grasp point. Write $d=r_e-r_t$ and $[d]_\times a=d\times a$ for $a\in\mathbb R^3$. For centre velocity $v_t$ and angular velocity $\omega_t$ in $\mathbb R^3$, the grasp twist is $v=(v_t+\omega_t\times d,\omega_t)$. The translation adjoint taking this twist **back to the centre** is

$$
X=\begin{pmatrix} I_3 &[d]_\times \\ 0 & I_3 \end{pmatrix},
\qquad Xv=\begin{pmatrix}v_t\\ \omega_t\end{pmatrix},
$$

where $I_3$ is the identity. For a rigid target of mass $m_t>0$ and symmetric positive definite inertia tensor $I_t$ about its centre in these axes, its spatial inertia at the grasp is

$$
M=X^\top\begin{pmatrix}m_t I_3 & 0 \\ 0 & I_t\end{pmatrix}X.
$$

Let the free-floating chaser have $n\ge 1$ joints, symmetric positive definite inertia $H$ on $\mathbb R^{6+n}$ and full end-effector Jacobian $J=[J_b\;J_m]$ from base and joint velocities to grasp twists in $\mathbb R^6$. At this configuration the three matrices

$$
M,\qquad C=H+J^\top M J,\qquad S=M^{-1}+JH^{-1}J^\top
$$

are symmetric positive definite. Here $C$ is the inertia with the target rigidly attached, and $S$ is the inverse effective inertia for relative motion at contact. This includes $d=0$ and requires no rank condition on the arm block $J_m$.

## Depends on

- [Base and joint Jacobians](free-floating-space-manipulator-kinematics-and-jacobians.md)
- [Chaser inertia](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Centre-of-mass spatial inertia](../robot-dynamics-and-control/spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Adjoint changes of twist coordinates](../robot-kinematics/adjoint-representation-and-wrench-transformation.md)
- [Positive definite matrices](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Proof depends on

- [Spatial inertia under a change of frame](../robot-dynamics-and-control/spatial-inertia-in-another-body-frame.md)
- [Spatial inertia and kinetic energy in angular-first coordinates](../robot-dynamics-and-control/spatial-inertia-kinetic-energy.md)
- [Positive definiteness of the inverse](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Positive definiteness implies positive semidefiniteness](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md)

## Expansion

Separate the change from centre to grasp coordinates from the two matrix inequalities. The frame change must identify the same target energy in both coordinates. The inequalities must cover singular arm Jacobians as well as a grasp at the centre of mass.

## Sources

The transport formula and the positivity results are derived here. The reference is for the rigid-grasp convention only.

- K. Yoshida, D. Dimitrov and H. Nakanishi, *On the capture of tumbling satellite by a space robot*, IEEE/RSJ IROS (2006), 4127–4132, [doi:10.1109/IROS.2006.281880](https://doi.org/10.1109/IROS.2006.281880), Sections II–III (not read; unverified).

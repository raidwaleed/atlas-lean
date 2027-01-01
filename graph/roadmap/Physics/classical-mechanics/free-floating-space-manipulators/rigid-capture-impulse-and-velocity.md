# Impulse and velocity at rigid satellite capture

A free-floating chaser grasps a rigid satellite in microgravity. Model the capture as an instantaneous, perfectly inelastic lock: configurations stay fixed, there is no external force or torque, and the grasp transmits the only impulse between the two systems. Joint actuators exert no impulse. Use the [grasp inertias](rigid-grasp-inertias.md): $H$ for the chaser, $M$ for the target at contact, $C=H+J^\top M J$ and $S=M^{-1}+JH^{-1}J^\top$. All twists use the same inertial axes, linear part first.

Write $u^\pm=(\dot x_b^\pm,\dot\theta^\pm)\in\mathbb R^{6+n}$ for the base twist and $n\ge 1$ joint rates, and $v^\pm\in\mathbb R^6$ for the target's twist at the grasp. Superscripts $-$ and $+$ mean just before and just after contact. The chaser twist is $Ju^\pm$, with $J=[J_b\;J_m]$ acting on both base and joint rates. When computing $Ju^-$ by [base elimination](umetani-yoshida-generalized-jacobian-matrix.md), include the incoming chaser momentum term as well as the generalized Jacobian applied to the joint rates.

Let $\Lambda\in\mathbb R^6$ be the impulse on the target, ordered as linear impulse and moment impulse about the grasp.

For every incoming pair $u^-,v^-$, the impulse balances and rigid lock

$$
H(u^+ - u^-)=-J^\top\Lambda,\qquad M(v^+ - v^-)=\Lambda,\qquad v^+=Ju^+
$$

have exactly one solution $(u^+,v^+,\Lambda)$. With the incoming twist difference $s=Ju^- - v^-$, it is

$$
\begin{aligned}
\Lambda &= S^{-1}s,\\
u^+ &= C^{-1}(Hu^-+J^\top Mv^-) \\
    &= u^- - H^{-1}J^\top S^{-1}s,\\
v^+ &= Ju^+.
\end{aligned}
$$

The impulse vanishes if and only if the two incoming twists agree, including their angular parts.

## Remarks

The source's claims beyond the statement above. Mathlib proves the matrix identity behind the inversion over any commutative ring: for compatible matrices $A$, $U$, $K$ and $V$ with $A$, $K$ and $K^{-1}+VA^{-1}U$ invertible, the inverse of $A+UKV$ is $A^{-1}-A^{-1}U(K^{-1}+VA^{-1}U)^{-1}VA^{-1}$ ([`Matrix.add_mul_mul_inv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L616 "Matrix.add_mul_mul_inv_eq_sub")). With $A=H$, $U=J^\top$, $K=M$ and $V=J$, this is the inverse of $C$, in terms of $S$.

## Depends on

- [Inertias for a rigid satellite grasp](rigid-grasp-inertias.md)
- [Base and joint Jacobians](free-floating-space-manipulator-kinematics-and-jacobians.md)
- [Base elimination and the generalized Jacobian](umetani-yoshida-generalized-jacobian-matrix.md)
- [Twists and their dual wrenches](../robot-kinematics/adjoint-representation-and-wrench-transformation.md)

## Proof depends on

- [Jacobian transpose and virtual power](../robot-kinematics/statical-duality-of-jacobian-and-joint-torques.md)
- [Woodbury identity for positive definite matrices](../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md)
- [Normal equations for the inverse-inertia update](../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/normal-equation.md)
- [Positive definiteness of the inverse](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)

## Expansion

The model needs a grasp impulse paired with the full base-and-arm velocity. Separate existence and uniqueness of the locked state from the equivalence of the two inverse formulas and the criterion for a zero impulse.

## Sources

The unique solution, both velocity formulas and the matching criterion are derived here. The reference is for the impulse–momentum model only.

- K. Yoshida, D. Dimitrov and H. Nakanishi, *On the capture of tumbling satellite by a space robot*, IEEE/RSJ IROS (2006), 4127–4132, [doi:10.1109/IROS.2006.281880](https://doi.org/10.1109/IROS.2006.281880), Sections II–III (not read; unverified).

# Kinetic energy lost in a rigid satellite grasp

Consider the [instantaneous rigid capture](rigid-capture-impulse-and-velocity.md) of a free-floating target with no external force or torque. Let $u^-,u^+\in\mathbb R^{6+n}$ be the chaser's base and joint velocities on either side of the impact, with $n\ge 1$ joints. Let $v^-,v^+\in\mathbb R^6$ be the corresponding target twists at contact. Use the full chaser Jacobian $J$ and the symmetric positive definite inertias $H$ of the chaser and $M$ of the target at the grasp, all at the unchanged configuration. The grasp imposes $v^+=Ju^+$.

For the total kinetic energies before and after the impact, set

$$
T^\pm=\tfrac12 (u^\pm)^\top H u^\pm+\tfrac12 (v^\pm)^\top M v^\pm.
$$

For the incoming twist difference $s=Ju^- - v^-$, the exact energy change is

$$
T^+-T^-=-\tfrac12 s^\top\bigl(M^{-1}+JH^{-1}J^\top\bigr)^{-1}s\le 0.
$$

The loss is strict for every $s\ne 0$ and zero for $s=0$.

## Depends on

- [Impulse and velocity at rigid satellite capture](rigid-capture-impulse-and-velocity.md)
- [Kinetic energy of the free-floating chaser](partitioned-block-inertia-matrix-of-a-space-manipulator.md)
- [Kinetic energy in grasp coordinates](../robot-dynamics-and-control/spatial-inertia-in-another-body-frame.md)

## Proof depends on

- [Positive definiteness of the grasp inertias](rigid-grasp-inertias.md)
- [Positive definiteness of the inverse](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)

## Expansion

Separate the energy change in terms of the impulse from the quadratic form in the incoming twist difference. The sign and equality cases concern the entire twist, including a purely angular mismatch.

## Sources

The energy identity and its strictness criterion are derived here. The reference is for the rigid impact convention only.

- K. Yoshida, D. Dimitrov and H. Nakanishi, *On the capture of tumbling satellite by a space robot*, IEEE/RSJ IROS (2006), 4127–4132, [doi:10.1109/IROS.2006.281880](https://doi.org/10.1109/IROS.2006.281880), Sections II–III (not read; unverified).

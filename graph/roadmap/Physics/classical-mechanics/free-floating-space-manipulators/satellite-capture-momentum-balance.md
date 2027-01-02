# Linear and angular momentum across satellite capture

For the [rigid capture](rigid-capture-impulse-and-velocity.md) of a satellite by a free-floating manipulator, measure both systems' momenta in inertial axes about the same fixed origin $O$. For a point at position $r\in\mathbb R^3$ relative to $O$, write

$$
D_r(P,L_r)=(P,L_r+r\times P)
$$

for the shift of linear momentum $P\in\mathbb R^3$ and angular momentum $L_r\in\mathbb R^3$ about that point to $O$.

Let $r_0$ and $r_e$ be the positions of the chaser's base centre of mass and the grasp. Write $u^\pm$ for the chaser's base twist and joint rates, $v^\pm$ for the target's grasp twist, $H$ for chaser inertia and $M$ for target spatial inertia at the grasp, with linear coordinates first. Let $\pi_b$ select the first six components of a generalized momentum, dual to the base twist. Just before and just after impact the total momentum is

$$
\mathcal P_O^\pm=(P^\pm,L_O^\pm)
=D_{r_0}\bigl(\pi_b(Hu^\pm)\bigr)+D_{r_e}(Mv^\pm).
$$

With no external force or torque during the impact, $\mathcal P_O^+=\mathcal P_O^-$. The joined system carries the sum of the two incoming momenta, whether or not their grasp twists matched.

Count any reaction wheels as part of the chaser throughout. In the base-and-arm impact model they are included in the base inertia, with no independent spin coordinate during impact. Once they spin independently, their momentum counts towards the same total.

For subsequent Newton–Euler motion of this closed collection of bodies, internal joint and wheel torques cannot change the total momentum. With no external force or torque, $P$ and $L_O$ remain equal to $P^+$ and $L_O^+$, respectively. Eliminating nonzero total linear momentum requires external linear impulse, and eliminating nonzero angular momentum about $O$ requires external angular impulse about $O$.

## Depends on

- [Impulse and velocity at rigid satellite capture](rigid-capture-impulse-and-velocity.md)
- [Base momentum and the choice of origin](conservation-of-linear-and-angular-momentum-in-microgravity.md)
- [Newton–Euler balance of each body](../robot-dynamics-and-control/lie-algebraic-newton-euler-equations-of-a-rigid-body.md)

## Proof depends on

- [Grasp velocity due to base motion](free-floating-space-manipulator-kinematics-and-jacobians.md)
- [Dual transport of moments](../robot-kinematics/adjoint-representation-and-wrench-transformation.md)
- [Target momentum in centre-of-mass coordinates](../robot-dynamics-and-control/spatial-inertia-kinetic-energy.md)
- [Free-floating momentum conservation](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Expansion

Separate the cancellation of the two contact impulses about a fixed origin from the balance during subsequent motion. The latter must include the rotors and distinguish angular impulse about that origin from linear impulse.

## Sources

The impact and post-capture balances are derived here. The references concern only the conventions for contact and for subsequent detumbling, respectively.

- K. Yoshida, D. Dimitrov and H. Nakanishi, *On the capture of tumbling satellite by a space robot*, IEEE/RSJ IROS (2006), 4127–4132, [doi:10.1109/IROS.2006.281880](https://doi.org/10.1109/IROS.2006.281880), Sections II–III (not read; unverified).
- A. Flores-Abad, O. Ma, K. Pham and S. Ulrich, *A review of space robotics technologies for on-orbit servicing*, Progress in Aerospace Sciences 68 (2014), 1–26, [doi:10.1016/j.paerosci.2014.03.002](https://doi.org/10.1016/j.paerosci.2014.03.002), Section 4 (not read; unverified).

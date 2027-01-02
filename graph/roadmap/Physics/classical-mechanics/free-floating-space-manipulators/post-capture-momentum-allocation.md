# Reactionless momentum allocation after capture

Detumbling the base after a rigid grasp is a redistribution problem, not a requirement that the total momentum vanish. At a fixed configuration of the joined system let $P^+$ and $L_O^+$ be the [conserved momenta](satellite-capture-momentum-balance.md) in inertial axes, $r_g$ the position of the combined centre of mass relative to the inertial origin $O$, and $R\in\mathrm{SO}(3)$ the rotation from base to inertial axes. The angular momentum to allocate in base axes is

$$
\ell=R^\top(L_O^+-r_g\times P^+).
$$

Take as the model for this allocation problem the following centroidal balance in base axes after eliminating translation:

$$
K\omega+Bz+Ah=\ell.
$$

Here $\omega\in\mathbb R^3$ is the base angular velocity, $z\in\mathbb R^n$ the rates of $n\ge 1$ arm joints and $h\in\mathbb R^m$ the axial momenta of $m\ge 1$ reaction wheels relative to inertial space. The symmetric positive definite $3\times 3$ matrix $K$ is the locked centroidal inertia with the axial wheel inertias excluded. The $3\times n$ matrix $B$ maps joint rates to centroidal angular momentum at zero base rotation. Both matrices account for the attached target. The columns of $A\in\mathbb R^{3\times m}$ are the unit wheel axes fixed in the base; the axial spin contribution is counted only in $Ah$.

Given a set $U\subseteq\mathbb R^n$ of admissible joint rates (possibly empty, in which case there is no allocation) and wheel capacities $b_i>0$ for $1\le i\le m$, a **reactionless allocation** at this configuration is a pair $(z,h)$ satisfying

$$
z\in U,\qquad |h_i|\le b_i\quad(1\le i\le m),\qquad Bz+Ah=\ell.
$$

The allocation prescribes $\omega=0$. The arm carries $Bz$ and the wheels carry the residual $\ell-Bz$, with equality allowed at saturation. Given such an allocation $(z,h)$, define an **admissible adjustment** at fixed configuration and fixed wheel momenta to be a change of joint rates $\delta z\in\mathbb R^n$ satisfying

$$
z+\delta z\in U,\qquad B\,\delta z=0.
$$

It is the adjustment that must lie in $\ker B$, not necessarily the original rate $z$. These definitions impose no rank condition on $A$ or $B$ and allow nonzero $\ell$. They concern one instant, not the existence of a feasible allocation or a trajectory reaching one.

## Related models

For comparison, see the [wheel array model](../flight-and-spaceflight/spacecraft-attitude-dynamics-and-control/reaction-wheel-array-dynamics.md), [wheel momentum envelope](../flight-and-spaceflight/spacecraft-attitude-dynamics-and-control/reaction-wheel-momentum-envelope-and-null-space-redistribution.md), [reaction null-space](reaction-null-space-definition-and-existence.md) and [reactionless manipulation at zero momentum](reactionless-manipulation-zero-base-attitude-disturbance.md).

## Expansion

Separate the feasible pairs of arm rates and wheel momenta from the allowed adjustments of a given pair. Include the single-joint, single-wheel case, empty rate sets and wheels at a capacity limit.

## Depends on

- [Linear and angular momentum across satellite capture](satellite-capture-momentum-balance.md)
- [Eliminating translation in the centre-of-mass frame](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Proof depends on

None: the allocation and its admissible adjustments are definitions.

## Sources

The allocation and adjustment conditions are derived here from the stated balance. The references concern only the conventions for capture and for subsequent detumbling, respectively.

- K. Yoshida, D. Dimitrov and H. Nakanishi, *On the capture of tumbling satellite by a space robot*, IEEE/RSJ IROS (2006), 4127–4132, [doi:10.1109/IROS.2006.281880](https://doi.org/10.1109/IROS.2006.281880), Sections II–III (not read; unverified).
- A. Flores-Abad, O. Ma, K. Pham and S. Ulrich, *A review of space robotics technologies for on-orbit servicing*, Progress in Aerospace Sciences 68 (2014), 1–26, [doi:10.1016/j.paerosci.2014.03.002](https://doi.org/10.1016/j.paerosci.2014.03.002), Section 4 (not read; unverified).

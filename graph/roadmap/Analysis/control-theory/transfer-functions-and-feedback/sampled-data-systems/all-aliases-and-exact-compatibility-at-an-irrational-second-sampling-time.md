# All aliases and exact compatibility at an irrational second sampling time

A speed is a continuous, strictly positive, one-periodic function $v$ on $\mathbb R$. The observations on $\mathbb T=\mathbb R/\mathbb Z$ are whole forward maps $x(0)\mapsto x(t)$ of $\dot x=v(x)$, the characteristics of $u_t+v(x)u_x=0$. They do not specify an integer number of turns.

For an orientation-preserving $C^1$ circle diffeomorphism $J$, put $D(J)=\sup_{n\in\mathbb Z,\ x\in\mathbb T}(J^n)'(x)$, taking derivatives of increasing lifts and including the identity and inverse iterates. When $D(J) < \infty$, define

$$
V_J(x)=\sup_{n\in\mathbb Z}\frac{1}{(J^n)'(x)},\qquad
\rho_J(x)=\frac{1/V_J(x)}{\int_0^1 1/V_J(s)\,ds},\qquad
H_J(x)=\int_0^x\rho_J(s)\,ds.
$$

Use $H_J$ also for the induced circle coordinate. Write $R_a(y)=y+a\pmod 1$ and take rotation angles in $[0,1)$.

Let $F$ be such a diffeomorphism with $D(F) < \infty$ and $H_F F H_F^{-1}=R_\alpha$. The speeds with time-one map $F$ are exactly

$$
v(x)=\frac{\omega}{\rho_F(x)\,g(H_F(x))},\qquad
\omega=\alpha+k>0,\quad k\in\mathbb Z,
$$

where $g$ is continuous, positive and one-periodic, $\int_0^1 g(y)\,dy=1$ and $g(y+\alpha)=g(y)$ for every $y$. For irrational $\alpha$ one must have $g=1$. For $\alpha=p/q$ in lowest terms with $q>0$, the allowed functions are precisely the positive continuous functions of mean one having $1/q$ as a period, not necessarily their least period.

A realizable map with a fixed point is the identity. For the identity every positive continuous one-periodic shape is allowed, scaled so that its turn rate $\omega=(\int_0^1 1/v(x)\,dx)^{-1}$ is a positive integer.

Now let $F,G$ be orientation-preserving $C^1$ circle diffeomorphisms observed at times $1,\tau$ respectively, with $\tau>0$ irrational. They arise from the same speed if and only if all three conditions hold:

1. Some $J\in\{F,G\}$ satisfies $D(J) < \infty$ and has irrational rotation number modulo one.
2. The maps commute. In the coordinate $H_J$ both are then rotations, say $H_J F H_J^{-1}=R_\alpha$ and $H_J G H_J^{-1}=R_\beta$.
3. There is a real $\omega>0$ with $\omega-\alpha\in\mathbb Z$ and $\tau\omega-\beta\in\mathbb Z$.

There is at most one such $\omega$. When the conditions hold the speed is unique and equals $v(x)=\omega/H_J'(x)$. This test concerns exact maps, not noisy observations or two individual trajectories.

## Depends on

- [Rotation number of a lift](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/has-rotation-number.md)

## Proof depends on

- [Optimal positive speed profile for one sampled circle flow](optimal-positive-speed-profile-for-one-sampled-circle-flow.md) for the bounded-iterate test and the normalized coordinate.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md) and [The integral over one period is independent of the starting point](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/integral-over-a-period.md) for comparing travel times.
- [Infinite additive order detects density](../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/dense-rotations-of-a-circle/infinite-additive-order-detects-density.md) and [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md) for invariant functions and commuting maps.

## Related topics

- [Fibres of the irrational rotation coordinate](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/irrational-rotation-fibres.md)

## Expansion

Compare the normalized reciprocal speed with $\rho_F$ in the coordinate $H_F$. Distinguish the choice of an invariant density from the choice of a positive lift of the angle. For two sampling times, allow either observation to supply the irrational rotation coordinate.

## Sources

The classification and compatibility test are derived here. For the transport equation and its characteristic ODE: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=37), University of Toronto APM346, snapshot of 7 June 2021, §2.1.1, (2.1.1)–(2.1.2), printed p. 27 (not read; unverified).

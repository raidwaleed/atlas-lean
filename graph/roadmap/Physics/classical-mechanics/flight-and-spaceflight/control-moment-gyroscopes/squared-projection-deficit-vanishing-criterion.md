# Vanishing criterion for the squared projection deficit of a rotor

For a rotor $i$ in a cluster of $m\ge 3$ single-gimbal control moment gyroscopes with
common rotor momentum magnitude $h_0>0$, let $g_i$ and $h_i$ be the perpendicular unit
gimbal and spin axes at the current angle, and let $t_i=g_i\times h_i$ be the unit torque
axis. For every unit vector $u\in\mathbb R^3$, with $p_i(u)=\sqrt{1-(u^\top g_i)^2}$,
the following conditions are equivalent:

1. $p_i(u)^2-(u^\top h_i)^2=0$.
2. $u\perp t_i$, that is, $u^\top t_i=0$.
3. $u^\top h_i=p_i(u)$ or $u^\top h_i=-p_i(u)$.

In the axial cases $u=\pm g_i$, we have $p_i(u)=0$, $u^\top h_i=0$, and $u^\top t_i=0$,
so both signed conditions coincide at zero and hold simultaneously.

## Depends on

- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

- [Torque-axis identity for the squared projection deficit of a rotor](squared-projection-deficit-torque-identity.md)

## Sources

Derived here using the single-gimbal rotor conventions.

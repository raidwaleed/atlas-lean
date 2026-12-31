# Projection deficit of a CMG cluster

Fix a cluster of $m\ge 3$ single-gimbal control moment gyroscopes (CMGs) of common rotor momentum magnitude $h_0>0$ and a configuration of its gimbal angles. For each $1\le i\le m$ let $g_i\in\mathbb R^3$ be the fixed unit gimbal axis and $h_i\in\mathbb R^3$ the unit spin axis at this configuration, which is perpendicular to $g_i$.

The **projection deficit** in the direction of a unit vector $u\in\mathbb R^3$ is defined by

$$
D(u)=h_0^2\sum_{i=1}^m\bigl(1-(u^\top g_i)^2-(u^\top h_i)^2\bigr).
$$

So $D(u)=h_0^2\sum_{i=1}^m\bigl(p_i(u)^2-(u^\top h_i)^2\bigr)$ with $p_i(u)=\sqrt{1-(u^\top g_i)^2}$.

## Sources

The rotor conventions are those of [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md). The projection deficit is defined here.

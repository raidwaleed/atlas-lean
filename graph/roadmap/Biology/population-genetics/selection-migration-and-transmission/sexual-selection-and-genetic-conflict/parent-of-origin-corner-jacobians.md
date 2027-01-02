# Jacobians at the monomorphic states under parent-of-origin effects

Let $T$ be the map of [gamete frequencies under parent-of-origin effects on
viability](parent-of-origin-viability-recurrence.md), with constant positive
viabilities $w_{s1},u_s,v_s,w_{s3}$ for $s\in\{f,m\}$. Its rational formula is
defined, with positive denominators, on an open subset of $\mathbb{R}^2$
containing $[0,1]^2$, and it has a [Fréchet derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) at
$z_0=(0,0)$ and at $z_1=(1,1)$. With both rows and columns ordered as
$(f,m)$, these derivatives are the matrices

$$J_0=\frac12\begin{pmatrix}
u_f/w_{f3}&v_f/w_{f3}\\
u_m/w_{m3}&v_m/w_{m3}
\end{pmatrix},\qquad
J_1=\frac12\begin{pmatrix}
v_f/w_{f1}&u_f/w_{f1}\\
v_m/w_{m1}&u_m/w_{m1}
\end{pmatrix}.$$

## Depends on

- [Gamete frequencies under parent-of-origin effects on viability](parent-of-origin-viability-recurrence.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- The [two-sex boundary theorem](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md), statement, orders the rows and columns as $(f,m)$. The two Jacobians are derived here.

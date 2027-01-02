# Boundary stability with parent-of-origin effects on viability

Let $T$ be the map of [gamete frequencies under parent-of-origin effects on
viability](parent-of-origin-viability-recurrence.md), with constant positive
viabilities $w_{s1},u_s,v_s,w_{s3}$ for $s\in\{f,m\}$, and let $J_0$ and $J_1$
be its [Jacobians at the monomorphic states](parent-of-origin-corner-jacobians.md)
$z_0=(0,0)$ and $z_1=(1,1)$. For $i\in\{0,1\}$, let $(a,b)$ and $(c,d)$ be the
rows of $J_i$; its spectral radius is

$$\rho_i=\frac{a+d+\sqrt{(a-d)^2+4bc}}{2}.$$

Use the [two-sex boundary theorem's definitions of stability on the square](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md).
The state $z_i$ is locally asymptotically stable if $\rho_i<1$ and unstable
if $\rho_i>1$. The test makes no assertion for $\rho_i=1$. When
$u_s=v_s=w_{s2}$ in each sex, $\rho_0$ and $\rho_1$ equal that theorem's
multipliers $\lambda_0$ and $\lambda_1$, respectively.

## Depends on

- [Gamete frequencies under parent-of-origin effects on viability](parent-of-origin-viability-recurrence.md)
- [Jacobians at the monomorphic states under parent-of-origin effects](parent-of-origin-corner-jacobians.md)
- [Stability of the monomorphic states under differential viability selection in the two sexes](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md)

## Proof depends on

- [Strict stability test at a corner of the square with a positive Jacobian](corner-stability-with-a-positive-jacobian.md)

## Sources

- The [two-sex boundary theorem](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md), statement, supplies the stability conventions and the multipliers $\lambda_0,\lambda_1$. The test is derived here.

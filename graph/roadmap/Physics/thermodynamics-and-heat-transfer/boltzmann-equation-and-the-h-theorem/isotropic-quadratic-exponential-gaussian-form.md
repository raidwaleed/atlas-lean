# Gaussian form of an isotropic quadratic exponential

Let $a,c\in\mathbb R$ with $c<0$ and let $b\in\mathbb R^3$. Define

$$
T=-\frac{1}{2c},\qquad u=Tb,\qquad
\rho=(2\pi T)^{3/2}\exp\!\left(a+\frac{T|b|^2}{2}\right).
$$

Then $T>0$ and $\rho>0$, and for every $v\in\mathbb R^3$,

$$
\exp(a+b\cdot v+c|v|^2)
=\rho(2\pi T)^{-3/2}\exp\!\left(-\frac{|v-u|^2}{2T}\right).
$$

This completes the square in $\mathbb R^3$ and writes the exponential as a
Maxwellian with density $\rho$, mean velocity $u$, and temperature $T$.

## Depends on

- [Maxwellian in velocity coordinates](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md)

## Proof depends on

None. The identity follows by expanding $|v-Tb|^2$ and applying the addition law
for the real exponential.

## Sources

See the [equality-case references](README.md#sources) for the Gaussian form.
The parameter conversion is derived here.

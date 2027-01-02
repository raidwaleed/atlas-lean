# Scaling of the Thomas–Fermi energy

Use Hartree atomic units and $q\ge1$ spin states. Let $K\ge1$ nuclei have charges $Z_1,\dots,Z_K > 0$ at distinct positions $R_1,\dots,R_K\in\mathbb R^3$, let $\lambda\ge0$, and let $E^{\mathrm{TF}}(\lambda;Z_1,\dots,Z_K;R_1,\dots,R_K)$ be the [Thomas–Fermi energy](thomas-fermi-functional-and-energy.md) with $\lambda$ electrons, nuclear repulsion included.

Theorem. For every real $\mu > 0$,

$$E^{\mathrm{TF}}(\mu\lambda;\mu Z_1,\dots,\mu Z_K;\mu^{-1/3}R_1,\dots,\mu^{-1/3}R_K)=\mu^{7/3}E^{\mathrm{TF}}(\lambda;Z_1,\dots,Z_K;R_1,\dots,R_K).$$

In particular the [neutral atomic Thomas–Fermi energy](neutral-atomic-thomas-fermi-energy.md) satisfies $e(Z)=e(1)\,Z^{7/3}$ for every real $Z > 0$: take $K=1$, $Z_1=1$, $R_1=0$, $\lambda=1$ and $\mu=Z$.

See [Scaling of the neutral atomic Thomas–Fermi energy for two spin states](scaling-of-the-neutral-atomic-energy-for-two-spin-states.md) for the last formula with $q=2$.

## Depends on

- [Thomas–Fermi functional and energy](thomas-fermi-functional-and-energy.md): the energy $E^{\mathrm{TF}}(\lambda)$
- [Neutral atomic Thomas–Fermi energy](neutral-atomic-thomas-fermi-energy.md): the energy $e(Z)$

## Proof depends on

- [Thomas–Fermi functional in Hartree atomic units](thomas-fermi-functional-in-atomic-units.md): the four terms of the functional

## Proof sketch

For $\mu > 0$ and an admissible density $\rho$ put $\rho_\mu(x)=\mu^2\rho(\mu^{1/3}x)$. The map $\rho\mapsto\rho_\mu$ is a bijection of the admissible densities, with inverse $\rho\mapsto\rho_{1/\mu}$, and $\int\rho_\mu=\mu\int\rho$. So it maps the densities of integral $\lambda$ onto those of integral $\mu\lambda$.

Each of the four terms of the functional for the charges $\mu Z_k$ at the positions $\mu^{-1/3}R_k$, evaluated at $\rho_\mu$, is $\mu^{7/3}$ times the corresponding term for $Z_k$, $R_k$ at $\rho$. For the integrals change variables by $x=\mu^{-1/3}y$:

$$\int\rho_\mu^{5/3}\,dx=\mu^{7/3}\int\rho^{5/3}\,dy,\qquad\int\frac{\mu Z_k}{|x-\mu^{-1/3}R_k|}\,\rho_\mu(x)\,dx=\mu^{7/3}\int\frac{Z_k}{|y-R_k|}\,\rho(y)\,dy,\qquad D(\rho_\mu,\rho_\mu)=\mu^{7/3}D(\rho,\rho).$$

In the nuclear repulsion the charges give the factor $\mu^2$ and the distances the factor $\mu^{1/3}$. Take the infimum over the admissible densities $\rho$ of integral $\lambda$.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>

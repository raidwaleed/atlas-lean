# Thomas–Fermi functional and energy

Units and data. Use Hartree atomic units $\hbar=m_e=e=1$, so electrons have kinetic energy $-\frac12\Delta$, and let the natural number $q$ be the number of spin states. Let $K\ge0$ nuclei have real charges $Z_1,\dots,Z_K$ at positions $R_1,\dots,R_K\in\mathbb R^3$, and put

$$V(x)=\sum_{k=1}^K\frac{Z_k}{|x-R_k|},\qquad D(\rho,\rho)=\frac12\int_{\mathbb R^3}\int_{\mathbb R^3}\frac{\rho(x)\,\rho(y)}{|x-y|}\,dy\,dx,\qquad U=\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|}.$$

For a function $\rho\ge0$ on $\mathbb R^3$ with $\rho$ and $\rho^{5/3}$ integrable, that is, an [admissible density](admissible-thomas-fermi-densities.md), the [Thomas–Fermi functional](thomas-fermi-functional-in-atomic-units.md) is

$$\mathcal E^{\mathrm{TF}}(\rho)=\gamma_q\int_{\mathbb R^3}\rho^{5/3}\,dx-\int_{\mathbb R^3}V\rho\,dx+D(\rho,\rho)+U,$$

where $\gamma_q$ is the [Thomas–Fermi constant](thomas-fermi-constant.md)

$$\gamma_q=\frac3{10}\Big(\frac{6\pi^2}q\Big)^{2/3}.$$

Definition. For real $\lambda$ the Thomas–Fermi energy with $\lambda$ electrons is

$$E^{\mathrm{TF}}(\lambda)=E^{\mathrm{TF}}(\lambda;Z_1,\dots,Z_K;R_1,\dots,R_K)=\inf\Big\{\mathcal E^{\mathrm{TF}}(\rho):\rho\ge0,\ \rho\in L^1\cap L^{5/3},\ \int_{\mathbb R^3}\rho\,dx=\lambda\Big\}.$$

Here a quotient by $0$ and the integral of a function that is not integrable are $0$, and the infimum of a set of real numbers that is empty or not bounded below is $0$. So $E^{\mathrm{TF}}(\lambda)=0$ for $\lambda < 0$.

See [Thomas–Fermi energy functional](../../../StatisticalMechanics/quantum-statistical-mechanics/stability-of-matter/thomas-fermi-energy-functional.md) for a general kinetic constant and the infimum over all admissible densities, [Neutral Thomas–Fermi energy](neutral-thomas-fermi-energy.md) for the case $\lambda=\sum_kZ_k$, and [Scaling of the Thomas–Fermi energy](scaling-of-the-thomas-fermi-energy.md) for the energy after a common scaling of the charges, the positions and the electron number.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>

# Thomas–Fermi functional in Hartree atomic units

Units and data. Use Hartree atomic units $\hbar=m_e=e=1$, so electrons have kinetic energy $-\frac12\Delta$, and let the natural number $q$ be the number of spin states. Let $K\ge0$ nuclei have real charges $Z_1,\dots,Z_K$ at positions $R_1,\dots,R_K\in\mathbb R^3$, and put

$$V(x)=\sum_{k=1}^K\frac{Z_k}{|x-R_k|},\qquad D(\rho,\rho)=\frac12\int_{\mathbb R^3}\int_{\mathbb R^3}\frac{\rho(x)\,\rho(y)}{|x-y|}\,dy\,dx,\qquad U=\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|}.$$

Definition. The Thomas–Fermi functional of a function $\rho:\mathbb R^3\to\mathbb R$ is

$$\mathcal E^{\mathrm{TF}}(\rho)=\gamma_q\int_{\mathbb R^3}\rho^{5/3}\,dx-\int_{\mathbb R^3}V\rho\,dx+D(\rho,\rho)+U,\qquad\gamma_q=\frac3{10}\Big(\frac{6\pi^2}q\Big)^{2/3}.$$

Here a quotient by $0$ is $0$, so that $\gamma_0=0$ and two nuclei at the same position contribute $0$ to $U$, and the integral of a function that is not integrable is $0$. For $r<0$ the real power $r^{5/3}$ is $|r|^{5/3}\cos\frac{5\pi}3=\frac12|r|^{5/3}$; for a density, $\rho\ge0$, this case does not occur.

See [Thomas–Fermi constant in Hartree atomic units](thomas-fermi-constant.md) for $\gamma_q$, [Admissible densities of Thomas–Fermi theory](admissible-thomas-fermi-densities.md) for the densities over which the infimum is taken, and [Thomas–Fermi functional and energy](thomas-fermi-functional-and-energy.md) for that infimum at a fixed electron number.

## Remarks

The source's claims beyond the statement above. For $q\ge1$, $K\ge1$, positive charges at distinct positions and an admissible density, this is the [Thomas–Fermi energy functional](../../../StatisticalMechanics/quantum-statistical-mechanics/stability-of-matter/thomas-fermi-energy-functional.md) $\mathcal E^{\mathrm{TF}}_\gamma$ with kinetic constant $\gamma=\gamma_q$. In this case the kinetic term integrates $\gamma_q\rho(x)^{5/3}$, the ground state energy per unit volume, in the limit of large volume, of a free Fermi gas with $q$ spin states and constant density $\rho(x)$. The other terms are the attraction of the nuclei, the classical (direct) Coulomb repulsion of the electron cloud and the repulsion of the nuclei.

The term $D(\rho,\rho)$ is the case $f=g=\rho$ of $D(f,g)=\frac12\int_{\mathbb R^3}\int_{\mathbb R^3}\frac{f(x)\,g(y)}{|x-y|}\,dy\,dx$, with the conventions above. If the integrand is integrable on $\mathbb R^3\times\mathbb R^3$, this is the integral $\frac12\iint_{\mathbb R^3\times\mathbb R^3}\frac{f(x)\,g(y)}{|x-y|}\,dx\,dy$ over the product.

Lieb and Simon studied this functional, and Lieb surveyed its theory in Section II of his 1981 review. It is used in [Teller's no-binding theorem](../../../StatisticalMechanics/quantum-statistical-mechanics/stability-of-matter/teller-no-binding-theorem.md), in the [Lieb–Simon asymptotic exactness theorem](lieb-simon-asymptotic-exactness-of-thomas-fermi.md) and, with a gradient term added, in the [Thomas–Fermi–von Weizsäcker theory](benguria-brezis-lieb-tfw-theorem.md) of Benguria, Brezis and Lieb.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §4, Definition 4.1 (the case $q=2$, without $U$). <https://doi.org/10.4007/annals.2003.158.509>

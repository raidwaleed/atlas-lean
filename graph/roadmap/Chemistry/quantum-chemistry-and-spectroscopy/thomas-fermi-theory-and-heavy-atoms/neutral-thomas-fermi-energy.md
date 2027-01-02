# Neutral Thomas–Fermi energy

Units and data. Use Hartree atomic units $\hbar=m_e=e=1$, so electrons have kinetic energy $-\frac12\Delta$, and let the natural number $q$ be the number of spin states. Let $K\ge0$ nuclei have real charges $Z_1,\dots,Z_K$ at positions $R_1,\dots,R_K\in\mathbb R^3$, and put

$$V(x)=\sum_{k=1}^K\frac{Z_k}{|x-R_k|},\qquad D(\rho,\rho)=\frac12\int_{\mathbb R^3}\int_{\mathbb R^3}\frac{\rho(x)\,\rho(y)}{|x-y|}\,dy\,dx,\qquad U=\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|}.$$

Definition. The neutral Thomas–Fermi energy of these nuclei is the [Thomas–Fermi energy](thomas-fermi-functional-and-energy.md) with $\lambda=\sum_kZ_k$ electrons, that is,

$$E^{\mathrm{TF}}(Z_1,\dots,Z_K;R_1,\dots,R_K)=\inf\Big\{\gamma_q\int_{\mathbb R^3}\rho^{5/3}\,dx-\int_{\mathbb R^3}V\rho\,dx+D(\rho,\rho)+U\;:\;\rho\ge0,\ \rho\in L^1\cap L^{5/3},\ \int_{\mathbb R^3}\rho\,dx=\sum_{k=1}^KZ_k\Big\},$$

where $\gamma_q=\frac3{10}(6\pi^2/q)^{2/3}$ and $\rho$ runs over functions on $\mathbb R^3$.

Here a quotient by $0$ and the integral of a function that is not integrable are $0$, and the infimum of a set of real numbers that is empty or not bounded below is $0$.

See [Neutral atomic Thomas–Fermi energy](neutral-atomic-thomas-fermi-energy.md) for one nucleus at the origin.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>

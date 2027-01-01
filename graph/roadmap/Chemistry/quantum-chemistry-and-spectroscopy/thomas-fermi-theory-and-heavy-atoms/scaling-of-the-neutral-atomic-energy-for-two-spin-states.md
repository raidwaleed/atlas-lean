# Scaling of the neutral atomic Thomas–Fermi energy for two spin states

Use Hartree atomic units $\hbar=m_e=e=1$, so electrons have kinetic energy $-\frac12\Delta$, and $q=2$ spin states. For real $Z > 0$ let $e(Z)$ be the [neutral atomic Thomas–Fermi energy](neutral-atomic-thomas-fermi-energy.md), that is, the infimum of

$$\frac3{10}(3\pi^2)^{2/3}\int_{\mathbb R^3}\rho^{5/3}\,dx-\int_{\mathbb R^3}\frac Z{|x|}\,\rho(x)\,dx+\frac12\int_{\mathbb R^3}\int_{\mathbb R^3}\frac{\rho(x)\,\rho(y)}{|x-y|}\,dy\,dx$$

over the functions $\rho\ge0$ on $\mathbb R^3$ with $\rho$ and $\rho^{5/3}$ integrable and $\int\rho=Z$.

Theorem. For every real $Z > 0$,

$$e(Z)=e(1)\,Z^{7/3}.$$

See [Scaling of the Thomas–Fermi energy](scaling-of-the-thomas-fermi-energy.md) for any number $q\ge1$ of spin states, any number $K\ge1$ of nuclei of positive charge at distinct positions and any electron number $\lambda\ge0$.

## Proof sketch

The map $\rho\mapsto Z^2\rho(Z^{1/3}\,\cdot\,)$ is a bijection from the admissible densities of integral $1$ onto those of integral $Z$. The change of variables $y=Z^{1/3}x$ shows that the functional for the charge $Z$ at the new density is $Z^{7/3}$ times the functional for the charge $1$ at $\rho$. Take the infimum over $\rho$.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §1, Remark 1.3, Eqs. (8)–(9). <https://doi.org/10.4007/annals.2003.158.509>

# Neutral atomic Thomas–Fermi energy

Definition. Use Hartree atomic units $\hbar=m_e=e=1$, so electrons have kinetic energy $-\frac12\Delta$, and let the natural number $q$ be the number of spin states. For real $Z$ the neutral atomic Thomas–Fermi energy $e(Z)$ is the [neutral Thomas–Fermi energy](neutral-thomas-fermi-energy.md) of one nucleus of charge $Z$ at the origin, that is,

$$e(Z)=\inf\Big\{\gamma_q\int_{\mathbb R^3}\rho^{5/3}\,dx-\int_{\mathbb R^3}\frac Z{|x|}\,\rho(x)\,dx+\frac12\int_{\mathbb R^3}\int_{\mathbb R^3}\frac{\rho(x)\,\rho(y)}{|x-y|}\,dy\,dx\;:\;\rho\ge0,\ \rho\in L^1\cap L^{5/3},\ \int_{\mathbb R^3}\rho\,dx=Z\Big\},$$

where $\gamma_q=\frac3{10}(6\pi^2/q)^{2/3}$ and $\rho$ runs over functions on $\mathbb R^3$.

Here a quotient by $0$ and the integral of a function that is not integrable are $0$, and the infimum of a set of real numbers that is empty or not bounded below is $0$. So $e(Z)=0$ for $Z < 0$.

See [Thomas–Fermi functional and energy](thomas-fermi-functional-and-energy.md) for several nuclei and any electron number, and [Scaling of the Thomas–Fermi energy](scaling-of-the-thomas-fermi-energy.md) for the dependence of $e(Z)$ on $Z$.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §1, Remark 1.3, Eqs. (8)–(9) (the case $q=2$). <https://doi.org/10.4007/annals.2003.158.509>

# Lieb–Simon existence theorem for Hartree–Fock ground states

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q\ge1$ spin states, $K\ge1$ nuclei with real charges $Z_k > 0$ at distinct $R_k\in\mathbb R^3$, $Z=\sum_kZ_k$, $V(x)=\sum_kZ_k/|x-R_k|$ and $U=\sum_{k < l}Z_kZ_l/|R_k-R_l|$. Let $N\ge0$ be an integer. For $L^2$-orthonormal $\varphi_1,\dots,\varphi_N\in H^1(\mathbb R^3;\mathbb C^q)$ let $\gamma(x,y)=\sum_i\varphi_i(x)\varphi_i(y)^*$ (a $q\times q$ matrix), $\rho(x)=\operatorname{tr}_{\mathbb C^q}\gamma(x,x)$ and

$$\mathcal E^{\mathrm{HF}}(\varphi)=\sum_{i=1}^N\int\Big(\tfrac12|\nabla\varphi_i|^2-V|\varphi_i|^2\Big)dx+\frac12\iint\frac{\rho(x)\rho(y)-\operatorname{tr}|\gamma(x,y)|^2}{|x-y|}\,dy\,dx+U,$$

with $\operatorname{tr}|\gamma(x,y)|^2=\operatorname{tr}(\gamma(x,y)\gamma(x,y)^*)$. Let $E^{\mathrm{HF}}(N)$ be the infimum over all such $N$-tuples, and call an $N$-tuple with $\mathcal E^{\mathrm{HF}}(\varphi)=E^{\mathrm{HF}}(N)$ a minimizer. For $N=0$ the only tuple is the empty one, and its energy is $U$.

The Fock operator of the tuple is

$$F_\gamma=-\tfrac12\Delta-V+\rho*|\cdot|^{-1}-K_\gamma,\qquad(K_\gamma f)(x)=\int\frac{\gamma(x,y)f(y)}{|x-y|}\,dy.$$

For $\chi\in H^1(\mathbb R^3;\mathbb C^q)$ and real $\varepsilon$, the equation $F_\gamma\chi=\varepsilon\chi$ is meant in the weak sense: for every $\psi:\mathbb R^3\to\mathbb C^q$ with compactly supported, continuously differentiable components,

$$\int\Big(\tfrac12\sum_{a=1}^3(\partial_a\psi)^*\partial_a\chi+\big(-V+\rho*|\cdot|^{-1}\big)\psi^*\chi\Big)dx-\iint\frac{\psi(x)^*\gamma(x,y)\chi(y)}{|x-y|}\,dy\,dx=\varepsilon\int\psi^*\chi\,dx.$$

Theorem. Suppose $N < Z+1$.

1. There is an orthonormal $N$-tuple $\varphi_1,\dots,\varphi_N$ in $H^1(\mathbb R^3;\mathbb C^q)$ with $\mathcal E^{\mathrm{HF}}(\varphi)=E^{\mathrm{HF}}(N)$.
2. For every minimizer $\varphi$ there are a unitary $N\times N$ matrix $(w_{ij})$ and real numbers $\varepsilon_1,\dots,\varepsilon_N < 0$ such that the orbitals $\varphi'_i=\sum_jw_{ij}\varphi_j$ again form a minimizer and $F_\gamma\varphi'_i=\varepsilon_i\varphi'_i$ for every $i$, where $F_\gamma$ is the Fock operator of $\varphi$.

See [Energy of a Slater determinant](hartree-fock-energy-of-a-determinant.md) for the energy and [Hartree–Fock equations](hartree-fock-equations.md) for the equations of stationary determinants.

## Remarks

The source's claims beyond the statement above. For $N\ge1$, $\mathcal E^{\mathrm{HF}}(\varphi)$ is the energy of the Slater determinant of the $\varphi_i$ under the clamped-nuclei Hamiltonian with nuclear repulsion. The abstract of Lieb and Simon states existence for neutral atoms and molecules and positive ions and radicals, and exponential falloff of the solutions. That the occupied orbitals are exactly the $N$ lowest eigenfunctions of $F_\gamma$ is the separate [no-unfilled-shells theorem](no-unfilled-shells-in-hartree-fock.md). For atoms with two spin states, Solovej restates the existence theorem as his Theorem 3.4 and the self-consistency of minimizers as his Theorem 3.11. For atoms with two spin states, the number of electrons that a Hartree–Fock atom can bind is settled up to a constant by [Solovej's theorem](solovej-asymptotic-neutrality-of-hartree-fock-atoms.md).

The equations of part 2 then also hold almost everywhere, with $\varphi'_i\in H^2(\mathbb R^3;\mathbb C^q)$, since by Hardy's inequality $V\varphi'_i$, $(\rho*|\cdot|^{-1})\varphi'_i$ and $K_\gamma\varphi'_i$ lie in $L^2$.

## Proof sketch

(outline; not compared with the source's proof)

For $N=0$ there is nothing to prove; let $N\ge1$. By Lieb's variational principle, $E^{\mathrm{HF}}(N)$ equals the infimum of the extended functional over $0\le\gamma\le1$ with $\operatorname{tr}\gamma=N$. Electrons can be added far away at arbitrarily small cost, so this is also the infimum over the larger convex set $\operatorname{tr}\gamma\le N$, on which the functional is weakly lower semicontinuous. A minimizing sequence is bounded in the kinetic norm, so a subsequence converges weakly to some $\gamma$ with $\operatorname{tr}\gamma\le N$, which minimizes the functional on this set.

The weak limit can have lost mass and can have fractional occupations, so first pass to a projection. If $\gamma$ had two fractional occupations, moving occupation from one of these orbitals to the other would change the energy by a quadratic function with negative leading coefficient, and one of the two directions would lower it; hence at most one occupation is fractional, and the energy is affine in it (its direct and exchange self-interactions cancel), so it can be rounded to $0$ or $1$ without raising the energy. The trace stays at most $N$, because $N$ is an integer. Let $m\le N$ be the rank of the resulting minimizing projection.

If $m < N$, the nuclei screened by the $m$ electrons have net charge $Z-m\ge Z-N+1 > 0$. For a normalized orbital orthogonal to the occupied ones and concentrated far away, the attraction by this net charge exceeds the kinetic energy and the exchange term is not positive, so adding it lowers the energy, contradicting minimality. Such an orbital exists. For a radial function $f$ supported in the shell $1<|x|<2$, the scaled copies $f(\cdot/R)$ with $R=R_0,2R_0,4R_0,\dots$ have disjoint supports. For large $R_0$ each has negative Fock energy, because the screened attraction, of order $(Z-m)/R$, exceeds the kinetic energy, of order $1/R^2$. The local terms do not couple them and the exchange term only lowers the form, so they span negative subspaces of every finite dimension, and one of dimension $m+1$ contains a unit vector orthogonal to the $m$ occupied orbitals. The essential spectrum of $F_\gamma$ is $[0,\infty)$. By the min–max principle, $F_\gamma$ then has infinitely many negative eigenvalues; this holds for every projection $\gamma$ of finite kinetic energy and rank $m < Z$. Hence $m=N$ and the minimizer is a Slater determinant.

Stationarity under orthonormality-preserving variations gives the Hartree–Fock equations. Removing the orbital $i$ changes the energy by $-\varepsilon_i$, so $\varepsilon_i\le E^{\mathrm{HF}}(N)-E^{\mathrm{HF}}(N-1) < 0$ by the binding inequality $E^{\mathrm{HF}}(N) < E^{\mathrm{HF}}(N-1)$ for $1\le N < Z+1$, which rests on the same long-range attraction.

The proof uses [Lieb's variational principle for Hartree–Fock theory](lieb-variational-principle-for-hartree-fock.md) and [Fock operator](fock-operator.md).

## Sources

- Elliott H. Lieb and Barry Simon, *The Hartree-Fock theory for Coulomb systems*, Communications in Mathematical Physics 53 (1977), no. 3, 185–194. <https://doi.org/10.1007/bf01609845>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §3, Theorem 3.4 (existence of Hartree–Fock minimizers for $N < Z+1$) and Theorem 3.11 (properties of minimizers); numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>

# Chandrasekhar mass of an ideal white dwarf

**Model.** The pressure $P$ and the mass density $\rho$ of the star satisfy $P = K\rho^{4/3}$ with

$$
K = \frac{(3\pi^2)^{1/3}\hbar c}{4(\mu_em_u)^{4/3}},
$$

where $\hbar c > 0$ and $\mu_em_u > 0$ is the mass per electron, $\mu_e$ in atomic mass units $m_u$. The proof sketch says how this law arises from an ideal electron gas.

The star is a static sphere of radius $R > 0$ in Newtonian hydrostatic equilibrium, a [free-surface model](free-surface-model.md) with this $K$ and the gravitational constant $G > 0$. That is, $\rho$ is continuous and positive on $[0, R)$, $P = K\rho^{4/3}$ is continuously differentiable on $[0, R)$, and

$$
P'(r) = -\frac{G\,m(r)\,\rho(r)}{r^2}\quad(0 < r < R), \qquad m(r) = \int_0^r 4\pi s^2\rho(s)\,ds,
$$

and the surface pressure is zero, $P(r) \to 0$ as $r \to R$. The central density is $\rho_c = \rho(0)$, and the mass of the star is $m(R)$.

**Theorem.** There are a number $\xi_1 > 0$ and a differentiable function $\theta$ on $[0, \xi_1]$, the $n = 3$ [Lane–Emden](../stellar-structure/lane-emden-equation.md) solution up to its first zero $\xi_1$: $\theta(0) = 1$, $\theta'(0) = 0$, $\theta > 0$ on $[0, \xi_1)$, $\theta(\xi_1) = 0$ and $(\xi^2\theta')' = -\xi^2\theta^3$ on $(0, \xi_1)$. With the derivative at $\xi_1$ taken from the left, $\omega_3 = -\xi_1^2\theta'(\xi_1)$ is positive.

For all positive values of $\hbar c$, $G$, $\mu_em_u$ and every central density $\rho_c > 0$, a star as above exists and is unique: two such stars have the same radius $R$, and the same density and pressure on $[0, R)$. With the length scale $\alpha = (K/(\pi G))^{1/2}\rho_c^{-1/3}$, its radius is $R = \alpha\xi_1$, its density is $\rho(r) = \rho_c\,\theta(r/\alpha)^3$ for $0 \le r < R$, and its mass is

$$
M_{\mathrm{Ch}} = \frac{\sqrt{3\pi}}{2}\,\omega_3\Big(\frac{\hbar c}{G}\Big)^{3/2}\frac{1}{(\mu_em_u)^2}.
$$

The numbers $\xi_1$ and $\omega_3$ do not depend on $\hbar c$, $G$, $\mu_em_u$ or $\rho_c$. So the mass is the same for all $\rho_c$.

## Remarks

The source's claims beyond the statement above.

**Radius.** The radius $R = \alpha\xi_1$ is proportional to $\rho_c^{-1/3}$ and [tends to $0$](../ideal-white-dwarf-mass-scaling/radius-tendsto-zero.md) as $\rho_c \to \infty$. This is not part of the formal statement.

**Zero surface pressure.** The same profile cut off at $\xi_b$ with $0 < \xi_b < \xi_1$ and held by a positive surface pressure satisfies the other hypotheses, with mass $4\pi\alpha^3\rho_c(-\xi_b^2\theta'(\xi_b)) < M_{\mathrm{Ch}}$. This is not part of the formal statement.

**Numerical value.** Numerically $\xi_1 \approx 6.89685$ and $\omega_3 \approx 2.01824$. With CODATA 2018 constants and $M_\odot = 1.98841 \times 10^{30}$ kg (IAU nominal $GM_\odot$ divided by $G$), $M_{\mathrm{Ch}} \approx 5.825\,\mu_e^{-2}M_\odot$, so $1.456\,M_\odot$ for $\mu_e = 2$ (helium, carbon, oxygen) and $1.256\,M_\odot$ for $\mu_e = 56/26$ (iron-56). The source quotes $5.836\,\mu_e^{-2}M_\odot$; the two values agree to 0.2%, and the comparison depends on the constants and the solar mass that each uses. These values come from integrating $\theta'' + (2/\xi)\theta' + \theta^3 = 0$ with classical fourth-order Runge–Kutta from $\xi_0 = 10^{-6}$, starting on the series $\theta = 1 - \xi^2/6 + \xi^4/40$, with step $h = 10^{-3}$ and again with $h = 10^{-4}$, and locating the zero by bisection inside the last step. Both step sizes give $\xi_1 = 6.896849$ and $\omega_3 = 2.018236$, and the same code reproduces $\xi_1 = \sqrt6$ ($n = 0$) and $\pi$ ($n = 1$) to eight digits. This is not part of the formal statement.

**Scope.** The model assumes complete degeneracy, the ultra-relativistic limit everywhere, no Coulomb interactions, no electron captures, Newtonian gravity, no rotation and a fixed $\mu_e$. With the full degenerate equation of state, the mass of the same model approaches this value only as the central density tends to infinity. The effects left out do not all act in one direction: Coulomb interactions, electron captures and general relativity can lower the maximum stable mass, while rotation can raise it. The commonly quoted $1.4\,M_\odot$ is a rounded figure, not a universal threshold. This is not part of the formal statement.

## Proof sketch

The zero-temperature Fermi-gas calculation motivates the value of $K$; it is not part of the formal statement. Let the electrons form an ideal Fermi gas with spin degeneracy $2$, so that the number density $n_e$ and the Fermi momentum $p_F$ satisfy $n_e = p_F^3/(3\pi^2\hbar^3)$. In the ultra-relativistic limit every electron has energy $pc$, and the pressure is $P = \frac13\int_0^{p_F} c\,p\,\frac{8\pi p^2}{h^3}\,dp = \frac{2\pi c}{3h^3}p_F^4$, where the factor $8\pi p^2/h^3$ counts both spin states. With $h = 2\pi\hbar$ this is $P = \frac{(3\pi^2)^{1/3}}{4}\,\hbar c\,n_e^{4/3}$. The ions supply the mass and no pressure, and charge neutrality gives $n_e = \rho/(\mu_em_u)$; so $P = K\rho^{4/3}$.

By [Lane–Emden equation of a polytropic star](../stellar-structure/lane-emden-equation.md), the cube root of the scaled density, $(\rho(\alpha\xi)/\rho_c)^{1/3}$, equals the solution $\theta$ of the $n = 3$ Lane–Emden problem for $0 \le \xi < R/\alpha$. This solution is unique and has a first zero $\xi_1$ by [Lane–Emden first zeros below index five and positivity at five](../stellar-structure/lane-emden-first-zero.md). The pressure tends to zero at the surface, so $R = \alpha\xi_1$. For $n = 3$, $\alpha^2 = 4K\rho_c^{-2/3}/(4\pi G)$, so $\alpha^3\rho_c = (K/(\pi G))^{3/2}$ and the central density cancels from the mass $M_{\mathrm{Ch}} = 4\pi\alpha^3\rho_c\omega_3 = 4\pi\,\omega_3(K/(\pi G))^{3/2}$ of [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md). Expanding $K^{3/2} = (3\pi^2)^{1/2}(\hbar c)^{3/2}/(8(\mu_em_u)^2)$ gives the closed form.

## Sources

- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, The Astrophysical Journal 74, 81–82 (1931), [doi:10.1086/143324](https://doi.org/10.1086/143324).
- S. Chandrasekhar, *The highly collapsed configurations of a stellar mass (second paper)*, Monthly Notices of the Royal Astronomical Society 95, 207–225 (1935), [doi:10.1093/mnras/95.3.207](https://doi.org/10.1093/mnras/95.3.207).
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Eqs. (3.36)–(3.37), (4.21)–(4.22) and Table 4.1 ($z_3 = 6.89685$, $\Theta_3 = 2.01824$).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), session 11 (equations of state; Lane–Emden solution applied to white dwarfs).

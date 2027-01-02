# Stationary Beta law and shape transition of a harmonically confined run-and-tumble particle

The position of a one-dimensional run-and-tumble particle in the harmonic potential $U(x)=\frac12\kappa x^2$ has an exact Beta stationary density on $(-v/\kappa,v/\kappa)$. The density has a single maximum at $0$ for $\gamma>\kappa$, is constant for $\gamma=\kappa$, and diverges at both ends of the interval for $\gamma<\kappa$.

Consider the confined one-dimensional run-and-tumble process $\dot{X}_t = -\kappa X_t + v \sigma_t$ with harmonic stiffness $\kappa > 0$, active speed $v > 0$, and dichotomous Poisson velocity $\sigma_t \in \{-1, +1\}$ flipping at rate $\gamma > 0$. Set the turning-point radius $x_e = v / \kappa > 0$. The drift satisfies $-\kappa x+v\le0$ for $x\ge x_e$ and $-\kappa x-v\ge0$ for $x\le-x_e$, so a trajectory never leaves $[-x_e,x_e]$ once it is inside. From every starting point, almost every trajectory enters this interval, because there is almost surely a stretch of time between two reversals that is long enough and in which the velocity points inward.

On $(-x_e, x_e)$, the coupled stationary Fokker–Planck equations $0 = -\partial_x[(-\kappa x \pm v) P_\pm] \mp \gamma(P_+ - P_-)$ with zero total probability flux admit a unique normalized stationary probability density $p_{\mathrm{st}} = P_+ + P_-$, given by the symmetric Beta law

$$
p_{\mathrm{st}}(x) = \frac{\Gamma\bigl(\frac{\gamma}{\kappa} + \frac{1}{2}\bigr)}{\sqrt{\pi}\,x_e\,\Gamma\bigl(\frac{\gamma}{\kappa}\bigr)} \left(1 - \frac{x^2}{x_e^2}\right)^{\frac{\gamma}{\kappa} - 1} \qquad (-x_e < x < x_e),
$$

and zero outside $(-x_e, x_e)$. As the dimensionless persistence ratio $\gamma / \kappa$ crosses $1$, $p_{\mathrm{st}}$ undergoes an active-to-passive shape transition: it is unimodal and vanishes at $\pm x_e$ for $\gamma > \kappa$ (recovering the Boltzmann Gaussian in the diffusive limit $\gamma, v \to \infty$ with $D = v^2/(2\gamma)$ fixed), uniform on $(-x_e, x_e)$ at $\gamma = \kappa$, and U-shaped with integrable power-law divergences at $\pm x_e$ for $0 < \gamma < \kappa$.

## Depends on

- [Orientation of a one-dimensional run-and-tumble motion](run-and-tumble-orientation.md)

## Proof depends on

- [Orientation of a one-dimensional run-and-tumble motion](run-and-tumble-orientation.md)
- [Kac's telegrapher equation and its diffusive scaling limit](kac-telegrapher-equation-and-diffusive-limit.md)
- [Beta density integrates to one](../../../distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md)

## Sources

- K. Kitahara, W. Horsthemke, and R. Lefever, *Coloured-noise-induced transitions: exact results for external dichotomous Markovian noise*, Phys. Lett. A 70(5–6) (1979), 377–379, [DOI](https://doi.org/10.1016/0375-9601(79)90336-0).
- A. Dhar, A. Kundu, S. N. Majumdar, S. Sabhapandit, and G. Schehr, *Run-and-tumble particle in one-dimensional confining potentials: steady-state, relaxation, and first-passage properties*, Phys. Rev. E 99 (2019), 032132, [APS](https://doi.org/10.1103/PhysRevE.99.032132).

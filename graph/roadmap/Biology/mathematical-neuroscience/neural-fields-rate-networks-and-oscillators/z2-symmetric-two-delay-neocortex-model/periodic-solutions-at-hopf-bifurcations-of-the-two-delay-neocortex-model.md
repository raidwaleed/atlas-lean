# Periodic solutions at Hopf bifurcations of the two-delay neocortex model

Consider the two-delay neocortex model and the factors $\Delta_\pm$ of its characteristic function at a symmetric equilibrium, as in [Symmetric equilibria and characteristic factorization of the two-delay neocortex model](symmetric-equilibria-and-characteristic-factorization.md), with the swap $\xi(x_1, x_2) = (x_2, x_1)$.

**Statement.** For a smooth swap-equivariant one-parameter family along a symmetric equilibrium branch, suppose the simple crossing and nonresonance conditions below hold and a Hopf theorem supplies a local periodic branch unique up to time translation at each small nonzero critical amplitude (the magnitude of the projection of the first Fourier coefficient onto the critical eigenvector). Then on this branch the periodic solutions are in-phase, $x_1(t) = x_2(t)$, if the critical roots are roots of $\Delta_-$, and anti-phase, $x_1(t) = x_2(t + T/2)$, if they are roots of $\Delta_+$, where $T$ is the least positive period.

The conditions at the critical value of the parameter are:

- *simple crossing:* the characteristic function $\Delta_+\Delta_-$ has simple roots $\pm i\omega_0$ with $\omega_0 > 0$, and the pair crosses the imaginary axis with nonzero speed;
- *nonresonance:* it has no other root at an integer multiple of $i\omega_0$.

## Remarks

The statement and its proof are derived here.

The values of $(k_1, k_2)$ at which $\Delta_\pm$ has a root $i\omega$ with $\omega \ne 0$ are given on the page above.

The nonresonance condition matters: for $S(x) = x$ and simple roots of $\Delta_+$ at $i\omega$ and $2i\omega$, the function with $x_1(t) = \varepsilon(\cos\omega t + \cos 2\omega t)$, $\varepsilon \ne 0$, and $x_2 = -x_1$ is a periodic solution with least positive period $T = 2\pi/|\omega|$ for which $x_1(t) = x_2(t + T/2)$ fails.

For in-phase solutions less is enough. On the functions with $x_1 = x_2$ the system is one equation, and its linearization at the equilibrium has the characteristic function $\Delta_-$. So if $\Delta_-$ has simple roots $\pm i\omega_0$, $\omega_0 > 0$, that cross the imaginary axis with nonzero speed, and no other root at an integer multiple of $i\omega_0$, then the Hopf theorem for this equation gives in-phase periodic solutions, whatever roots $\Delta_+$ has.

## Proof

The swap commutes with the equation, so it maps the orbits of the branch to orbits of the branch. It preserves the magnitude of the critical Fourier coefficient. By uniqueness up to time translation it is therefore a time shift on each orbit. Its square is the identity, so the shift is zero or half the least period. The critical eigenvector $p$ satisfies $\xi p = p$ for $\Delta_-$ and $\xi p = -p$ for $\Delta_+$, so its action on the nonzero critical first harmonic distinguishes the two cases: no shift for $\Delta_-$, half a period for $\Delta_+$.

## Depends on

- [Symmetric equilibria and characteristic factorization of the two-delay neocortex model](symmetric-equilibria-and-characteristic-factorization.md)

## Expansion

- Compare the statement with the source, and state a Hopf bifurcation theorem for delay differential equations on a page of its own.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2 (Theorems 1, 2, 5, 6 and 7). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171 (not read; unverified).

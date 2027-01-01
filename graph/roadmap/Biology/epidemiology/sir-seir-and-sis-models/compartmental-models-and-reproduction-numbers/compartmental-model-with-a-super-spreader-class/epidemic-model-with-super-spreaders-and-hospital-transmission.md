# Epidemic model with super-spreaders and hospital transmission

A closed population of size $N$ is split into susceptible $S$, exposed $E$, symptomatic infectious $I$, super-spreaders $P$, asymptomatic $A$, hospitalized $H$, recovered $R$ and dead $F$. The *epidemic model with super-spreaders and hospital transmission* is the system

$$
\begin{aligned}
S' &= -\frac{S}{N}\bigl(\beta I + l\beta H + \beta' P\bigr), &
E' &= \frac{S}{N}\bigl(\beta I + l\beta H + \beta' P\bigr) - \kappa E,\\
I' &= \kappa\rho_1 E - \varpi_i I, &
P' &= \kappa\rho_2 E - \varpi_p P,\\
A' &= \kappa(1 - \rho_1 - \rho_2) E, &
H' &= \gamma_a (I + P) - \varpi_h H,\\
R' &= \gamma_i (I + P) + \gamma_r H, &
F' &= \delta_i I + \delta_p P + \delta_h H,
\end{aligned}
$$

with $\varpi_i = \gamma_a + \gamma_i + \delta_i$, $\varpi_p = \gamma_a + \gamma_i + \delta_p$ and $\varpi_h = \gamma_r + \delta_h$. The rates $\beta, \beta', \kappa, \gamma_a, \gamma_i, \gamma_r, \delta_i, \delta_p, \delta_h$ are positive, the branch probabilities satisfy $\rho_1, \rho_2 \ge 0$ and $\rho_1 + \rho_2 \le 1$, and the relative hospital infectiousness satisfies $l \ge 0$. The number $A$ of asymptomatic individuals does not occur in the infection terms.

The right-hand side is defined for every real $N$ and every state in $\mathbb R^8$, where $S/N$ is read as $0$ for $N = 0$. In the model $N > 0$ and the eight numbers are nonnegative with the sum $N$.

See also [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md), [Stability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](stable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md), [Instability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](unstable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md) and [Stability of the disease-free equilibrium of an epidemic model with super-spreaders and hospital transmission](stability-of-the-disease-free-equilibrium-with-super-spreaders-and-hospital-transmission.md).

## Remarks

The following is derived here and is not part of the formal definition.

The equations for $S, E, I, P, H$ contain none of $A, R, F$. Along a solution on $[0, \infty)$,

$$
\begin{aligned}
A(t) &= A(0) + \kappa(1 - \rho_1 - \rho_2)\int_0^t E\,ds, \qquad R(t) = R(0) + \int_0^t \bigl(\gamma_i(I + P) + \gamma_r H\bigr)ds,\\
F(t) &= F(0) + \int_0^t \bigl(\delta_i I + \delta_p P + \delta_h H\bigr)ds .
\end{aligned}
$$

The eight right-hand sides have the sum $0$. So if the eight numbers have the sum $N$ at time $0$, then $S = N - (E + I + P + A + H + R + F)$ at every time.

For $N > 0$ every state with $E = I = P = H = 0$ is an equilibrium. The *disease-free equilibrium* $(N, 0, \dots, 0)$ is the one in which everybody is susceptible.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Eqs. (1)–(7), Theorem 1 and Section 4 (not read; unverified), <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).

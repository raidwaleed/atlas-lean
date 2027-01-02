# Open Michaelis–Menten mechanism with substrate inflow

**Model.** Substrate $S$ flows in at constant rate $k_0 \ge 0$ and is converted by enzyme $E$ through a complex $C$: $\varnothing \xrightarrow{k_0} S$, $S + E \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} C \xrightarrow{k_2} E + P$. With total enzyme $e_T = e + c$ conserved, and with rate constants $k_1, k_{-1}, k_2 \ge 0$ and $e_T \ge 0$, mass action gives on the first quadrant

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c. \tag{2.4}$$

The open standard quasi-steady-state approximation (sQSSA) replaces $c$ by $w(s) = k_1 e_T s/(k_1 s + k_{-1} + k_2)$ where the denominator is positive, giving $\dot s = k_0 - k_2 w(s)$; for $k_1 > 0$ this is $\dot s = k_0 - k_2 e_T s/(K_M + s)$ with $K_M = (k_{-1} + k_2)/k_1$.

See [Global solutions of the open Michaelis–Menten mechanism](open-michaelis-menten-mechanism/global-solutions-in-the-first-quadrant.md), [Stationary point of the open Michaelis–Menten mechanism](open-michaelis-menten-mechanism/stationary-point.md), [Periodic solutions of the open Michaelis–Menten mechanism](open-michaelis-menten-mechanism/periodic-solutions.md), [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate](open-michaelis-menten-mechanism/long-time-behaviour-below-the-maximal-clearance-rate.md), [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate](open-michaelis-menten-mechanism/long-time-behaviour-above-the-maximal-clearance-rate.md), [Long-time behaviour of the open Michaelis–Menten mechanism without binding or without product formation](open-michaelis-menten-mechanism/long-time-behaviour-without-binding-or-product-formation.md) and [Distinguished trajectories of the open Michaelis–Menten mechanism](open-michaelis-menten-mechanism/distinguished-trajectories.md).

1. **QSS parameter values.** Let $\psi(s,c) = k_1(e_T - c)s - (k_{-1} + k_2)c$. The QSS curve, the graph $c = w(s)$, $s > 0$ (with $w(s)$ read as $0$ if $k_1 = k_{-1} = k_2 = 0$), of the source's Eq. (4.1), is over $s > 0$ the whole zero set $\psi = 0$ of Eq. (4.2), unless $k_1 = k_{-1} = k_2 = 0$, where $\psi = 0$ everywhere. It is positively invariant for (2.4) exactly when $e_T = 0$, or $k_1 = 0$, or $k_0 = k_2 = 0$, or $k_{-1} = k_2 = 0$. For $k_{-1} + k_2 > 0$ the same holds for the graph over $s \ge 0$, where $w(0) = 0$. In the listed cases, if $k_0 = 0$, the curve consists of stationary points, so it is invariant for both directions of time; if $k_0 > 0$, solutions on it have $\dot s = k_0$ and leave it backward in time. For $k_{-1} = k_2 = 0$ and $k_1 > 0$, $\psi = k_1(e_T - c)s$ is reducible: the component $\{c = e_T\}$, of which the QSS curve is the part with $s > 0$, is invariant, but the component $\{s = 0\}$ is not when $k_0 k_1 e_T \ne 0$ (there $\dot s = k_0$), so the full zero set is not (here too invariant means positively invariant); for instance with $k_0 = k_1 = e_T = 1$ the solution through $(0,0)$ leaves $\{s(1-c) = 0\}$. The singular-perturbation (Tikhonov–Fenichel) parameter values relevant to the sQSSA are $k_0 = e_T = 0$ with the other rates positive, so in contrast to the closed mechanism QSS reduction is justified on a wider parameter set ($e_T$ small, $k_0$ not small) than singular perturbation reduction.
2. **Approach to the QSS curve.** Suppose that $k_{-1} + k_2 > 0$. The wedge of the states with $s \ge 0$ and

    $$\max\Bigl\{0,\ \frac{k_1e_Ts - k_0}{k_1s + k_{-1}}\Bigr\} \le c \le w(s)$$

    is positively invariant, where the quotient is read as $0$ if its denominator is $0$. If $k_0 = 0$, it consists of stationary points and is invariant for both directions of time; if $k_0 > 0$, the solution through the origin has $s < 0$ just before. On the wedge the squared distance to the QSS curve, taken in the direction of $c$, relaxes with fast time constant $(k_{-1} + k_2)^{-1}$ to a level of order $\varepsilon_*^2$: for every solution that starts in the wedge and every $t \ge 0$,

    $$\bigl(c(t) - w(s(t))\bigr)^2 \le \bigl(c(0) - w(s(0))\bigr)^2e^{-(k_{-1} + k_2)t} + \varepsilon_*^2, \qquad \varepsilon_* = \frac{k_0\, k_1 e_T}{(k_{-1} + k_2)^2}.$$

## Depends on

- [Michaelis constant](michaelis-constant.md)

## Proof depends on

- [Global solutions of the open Michaelis–Menten mechanism](open-michaelis-menten-mechanism/global-solutions-in-the-first-quadrant.md)

## Expansion

For item 1, the Lie derivative of $\psi$ along (2.4) restricted to $\psi = 0$, where $\dot c = \psi = 0$ and $\dot s = k_0 - k_2 c$, equals $\partial_s\psi\,\dot s = k_1(e_T - c)(k_0 - k_2 c)$, and invariance requires this to vanish on the whole curve, which yields the listed cases. For $k_{-1} = k_2 = 0$ it equals $k_0 k_1 (e_T - c)$, which vanishes on the component $c = e_T$ but, on the component $s = 0$, has the value $k_0 k_1 e_T$ at the origin (the value $1$ in the example above), so only the first component is invariant if $k_0 k_1 e_T \ne 0$. The same holds for $e_T = 0$ if $k_0 k_1 \ne 0$, since $\dot s = k_0$ on $\{s = 0\}$. Taking $\varepsilon_*$ small (for instance small total enzyme relative to $K_M$ with moderate inflow) justifies replacing $c$ by $w(s)$ after a fast transient of duration about $(k_{-1} + k_2)^{-1}$, and higher-order slow-manifold expansions show the singular-perturbation regime gives the more accurate reduction.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Sections 2–6 (Eqs. (2.4), (2.8), (3.1)–(3.3), (4.1)–(4.4), (4.16), Lemmas 1–2, Propositions 1–3, Remarks 1–2 and 4), <https://doi.org/10.3934/math.2021398> (PMC8208640).

# Mass-action model of autophosphorylation at a single site

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y ($y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), an external kinase E ($e$) phosphorylates X through a complex XE ($d$), and a phosphatase F ($f$) dephosphorylates Y through a complex YF ($c$). The *mass-action model* is the system

$$
\begin{aligned}
\dot x &= -k_1x^2 + k_4 c - k_5 e x + k_6 d - k_8 x y, & \dot d &= k_5 e x - (k_6+k_7)d, & \dot e &= -k_5 e x + (k_6+k_7)d,\\
\dot c &= k_2 f y - (k_3+k_4)c, & \dot f &= -k_2 f y + (k_3+k_4)c, & \dot y &= k_1x^2 - k_2 f y + k_3 c + k_7 d + k_8 x y.
\end{aligned}
$$

The rate constants $k_1, \dots, k_8$ are positive unless a page says otherwise, and the concentrations are nonnegative. The totals $A = x + y + c + d$ of the substrate, $B = c + f$ of phosphatase and $C = d + e$ of kinase are constant along solutions.

With no external kinase, $C = 0$, one has $d = e = 0$, and the derivative of $y + c$ is $k_1 x^2 + k_8 x y - k_4 c$. The Michaelis–Menten reduction for the phosphatase, with $K_{M1} = (k_3+k_4)/k_2$, puts the value $B y/(K_{M1} + y)$ at which $\dot c = 0$ in place of $c$ in this derivative, and neglects $c$ in the sums $y + c$ and $A = x + y + c$. The result is the *reduced equation*

$$
y' = k_1(A-y)^2 + k_8(A-y)\,y - \frac{B k_4\, y}{K_{M1} + y}.
$$

See also [Bistability from autophosphorylation at a single site](../bistability-from-autophosphorylation-at-a-single-site.md) and [Convergence to steady states in autophosphorylation at a single site](convergence-to-steady-states.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

- A good expansion compares the system, the totals and the reduction with Section 2 of the source, and defines them in Lean.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 2 (basic model and its reduction) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version.

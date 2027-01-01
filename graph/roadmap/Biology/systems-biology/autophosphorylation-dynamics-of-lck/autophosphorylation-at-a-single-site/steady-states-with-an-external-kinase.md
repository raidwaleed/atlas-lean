# Steady states of autophosphorylation at a single site with an external kinase

Consider the [mass-action model of autophosphorylation at a single site](mass-action-model.md) without the reaction $X + Y \to 2Y$, that is, with $k_8 = 0$, and let $k_1, \dots, k_7 > 0$. Let $(x, y, c, d, e, f)$ and $(x', y', c', d', e', f')$ be two steady states, that is, zeros of the right-hand sides

$$
\begin{aligned}
\dot x &= -k_1x^2 + k_4 c - k_5 e x + k_6 d, & \dot d &= k_5 e x - (k_6+k_7)d, & \dot e &= -k_5 e x + (k_6+k_7)d,\\
\dot c &= k_2 f y - (k_3+k_4)c, & \dot f &= -k_2 f y + (k_3+k_4)c, & \dot y &= k_1x^2 - k_2 f y + k_3 c + k_7 d.
\end{aligned}
$$

If all six concentrations of both are positive and both have the same totals $A = x + y + c + d$, $B = c + f$ and $C = d + e$, then they are equal. So for given totals there is at most one steady state with all concentrations positive.

See also [Bistability from autophosphorylation at a single site](../bistability-from-autophosphorylation-at-a-single-site.md).

## Remarks

The source's claims beyond the statement above. Kreusser and Rendall (2021), Section 4 (Lemma 2 and Theorem 4), state that for $k_8 = 0$ there are parameters, positive totals $A$, $B$ and $C$ included, for which the full system has three positive steady states (not read; unverified). The statement above contradicts this.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 2 (basic model) and Section 4 (Lemma 2, Theorem 4) (not read; unverified). <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; locators above refer to the arXiv version. The statement above is derived here.

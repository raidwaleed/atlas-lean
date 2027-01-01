# Basic reproduction number of an epidemic model with super-spreaders and hospital transmission

In the [epidemic model with super-spreaders and hospital transmission](epidemic-model-with-super-spreaders-and-hospital-transmission.md) let $N > 0$, take the infected compartments in the order $(E, I, P, H)$, and let

$$
\mathbf F = \begin{pmatrix} 0 & \beta & \beta' & l\beta\\ 0&0&0&0\\ 0&0&0&0\\ 0&0&0&0 \end{pmatrix}, \qquad
\mathbf V = \begin{pmatrix} \kappa & 0 & 0 & 0\\ -\kappa\rho_1 & \varpi_i & 0 & 0\\ -\kappa\rho_2 & 0 & \varpi_p & 0\\ 0 & -\gamma_a & -\gamma_a & \varpi_h \end{pmatrix}
$$

be the transmission matrix and the transition matrix at the disease-free equilibrium $(N, 0, \dots, 0)$.

**Proposition.** The [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) $R_0$ of the model, which is the spectral radius of the next-generation matrix $\mathbf F\mathbf V^{-1}$, is

$$
R_0 = \frac{\beta\rho_1\,(\gamma_a l + \varpi_h)}{\varpi_i\,\varpi_h} + \frac{(\beta\gamma_a l + \beta'\varpi_h)\,\rho_2}{\varpi_p\,\varpi_h} .
$$

See also [Stability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](stable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md), [Instability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](unstable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md), [Sensitivity indices of the branch probabilities in an epidemic model with super-spreaders and hospital transmission](sensitivity-to-the-branch-probabilities-with-super-spreaders-and-hospital-transmission.md) and [Sensitivity indices of the transmission coefficients in an epidemic model with super-spreaders and hospital transmission](sensitivity-to-the-transmission-coefficients-with-super-spreaders-and-hospital-transmission.md).

## Remarks

The source's claims beyond the statement above. The authors compute $R_0$ by the method of van den Driessche and Watmough, with the same result (not read; unverified). With the parameter values fitted to Wuhan case data in the source, $R_0 = 0.945$.

The following is derived here and is not part of the formal statement. At $S = N$ the equations of the infected compartments are the linear system with the matrix $\mathbf F - \mathbf V$. By the formula, $R_0$ is linear in $(\rho_1, \rho_2)$ and in $(\beta, \beta')$:

$$
R_0 = \frac{\beta(\gamma_a l + \varpi_h)}{\varpi_i\varpi_h}\,\rho_1 + \frac{\beta\gamma_a l + \beta'\varpi_h}{\varpi_p\varpi_h}\,\rho_2
= \beta\left(\frac{\rho_1(\gamma_a l + \varpi_h)}{\varpi_i\varpi_h} + \frac{\gamma_a l\rho_2}{\varpi_p\varpi_h}\right) + \beta'\,\frac{\rho_2}{\varpi_p} .
$$

Since all coefficients of $\rho_1$ and $\rho_2$ are positive, $R_0 = 0$ if and only if $\rho_1 = \rho_2 = 0$.

## Proof sketch

An exposed individual becomes symptomatic with probability $\rho_1$, then infects at rate $\beta$ for mean time $1/\varpi_i$ and is hospitalized with probability $\gamma_a/\varpi_i$, after which it infects at rate $l\beta$ for mean time $1/\varpi_h$, giving $\beta(\varpi_h + \gamma_a l)/(\varpi_i\varpi_h)$; the super-spreader branch gives $(\beta'\varpi_h + \beta\gamma_a l)/(\varpi_p\varpi_h)$. Because only $E$ receives new infections, $\mathbf F\mathbf V^{-1}$ has rank one: only its first row is nonzero, and its first entry is this expected sum. So its spectral radius is this number, which is nonnegative.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Eqs. (1)–(7), Theorem 1 and Section 4, <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
- P. van den Driessche, J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission", Mathematical Biosciences 180 (2002) 29–48, <https://doi.org/10.1016/S0025-5564(02)00108-6>.

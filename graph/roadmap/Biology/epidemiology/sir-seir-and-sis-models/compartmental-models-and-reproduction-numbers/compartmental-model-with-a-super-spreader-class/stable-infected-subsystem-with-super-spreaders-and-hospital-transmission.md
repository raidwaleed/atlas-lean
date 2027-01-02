# Stability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission

In the [epidemic model with super-spreaders and hospital transmission](epidemic-model-with-super-spreaders-and-hospital-transmission.md) let $N > 0$, let

$$
\mathbf F = \begin{pmatrix} 0 & \beta & \beta' & l\beta\\ 0&0&0&0\\ 0&0&0&0\\ 0&0&0&0 \end{pmatrix}, \qquad
\mathbf V = \begin{pmatrix} \kappa & 0 & 0 & 0\\ -\kappa\rho_1 & \varpi_i & 0 & 0\\ -\kappa\rho_2 & 0 & \varpi_p & 0\\ 0 & -\gamma_a & -\gamma_a & \varpi_h \end{pmatrix}
$$

be the transmission matrix and the transition matrix at the disease-free equilibrium $(N, 0, \dots, 0)$, for the infected compartments in the order $(E, I, P, H)$, and let $R_0$ be the [basic reproduction number of the model](basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),

$$
R_0 = \frac{\beta\rho_1\,(\gamma_a l + \varpi_h)}{\varpi_i\,\varpi_h} + \frac{(\beta\gamma_a l + \beta'\varpi_h)\,\rho_2}{\varpi_p\,\varpi_h} .
$$

**Theorem.** Every complex eigenvalue of $\mathbf F - \mathbf V$ has negative real part if and only if $R_0 < 1$.

See also [Instability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](unstable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md) and, for the whole system, [Stability of the disease-free equilibrium of an epidemic model with super-spreaders and hospital transmission](stability-of-the-disease-free-equilibrium-with-super-spreaders-and-hospital-transmission.md).

## Remarks

The source's claims beyond the statement above. The authors use the Liénard–Chipart conditions on the characteristic polynomial of the Jacobian in $(E, I, P, H)$, whose coefficients they rewrite in terms of $1 - R_0$ (not read; unverified).

The following is derived here and is not part of the formal statement. At $S = N$ the equations of the infected compartments are the linear system with the matrix $\mathbf F - \mathbf V$.

## Proof sketch

The entries of $\mathbf F$ are nonnegative, and $\mathbf V$ is a nonsingular M-matrix: its entries off the diagonal are at most $0$, and its eigenvalues are $\kappa, \varpi_i, \varpi_p, \varpi_h > 0$. So the general threshold theorem applies, see [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md).

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Theorem 1 (not read; unverified), <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
- P. van den Driessche, J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission", Mathematical Biosciences 180 (2002) 29–48, <https://doi.org/10.1016/S0025-5564(02)00108-6>.

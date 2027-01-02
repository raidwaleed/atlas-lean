# Next-generation reproduction number of an SEAIR model on a weighted mobility graph

Let $n \ge 1$ cities carry mobility weights $\omega(x,y) \ge 0$, the flow from city $y$ to city $x$, with $\omega(x,x) = 0$. Let $M = (\omega(x,y))$ be the adjacency matrix, $I_n$ the identity matrix and $D_\omega = \operatorname{diag}\big(\sum_y \omega(y,x)\big)$ the diagonal matrix of the column sums of $M$. For a function $f$ on the cities put

$$\Delta_\omega f(x) = \sum_y \big(\omega(x,y) f(y) - \omega(y,x) f(x)\big), \qquad \nabla_\omega f(x) = \sum_y \omega(x,y) f(y).$$

Let $\beta$ be the transmission rate, $\xi$ the relative infectiousness of asymptomatics, $\sigma > 0$ the incubation rate, $\theta$ the symptomatic fraction, $\gamma_A, \gamma_I > 0$ the removal rates, $\varepsilon \ge 0$ the fraction of symptomatics able to travel and $\beta^* = k\beta$ the in-transit transmission rate; $\beta$, $\xi$, $\theta$ and $k$ are real numbers. Put

$$V_{11} = \sigma I_n + D_\omega - M, \qquad V_{22} = \gamma_A I_n + D_\omega - M, \qquad V_{33} = \gamma_I I_n + \varepsilon(D_\omega - M),$$

$$F = \begin{pmatrix} 0 & \beta\xi I_n + \beta^*\xi M & \beta I_n + \beta^*\varepsilon M \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad V = \begin{pmatrix} V_{11} & 0 & 0 \\ -(1-\theta)\sigma I_n & V_{22} & 0 \\ -\theta\sigma I_n & 0 & V_{33} \end{pmatrix}.$$

Then the following hold.

1. The matrices $V_{11}$, $V_{22}$ and $V_{33}$ are invertible.
2. For all functions $E, A, I$ on the cities, $F$ applied to $(E, A, I)$ is $\big(\beta^*\nabla_\omega(\varepsilon I + \xi A) + \beta(I + \xi A),\ 0,\ 0\big)$.
3. For all functions $E, A, I$ on the cities, $V$ applied to $(E, A, I)$ has the three components $\sigma E - \Delta_\omega E$, $\gamma_A A - \Delta_\omega A - (1-\theta)\sigma E$ and $\gamma_I I - \varepsilon\Delta_\omega I - \theta\sigma E$.
4. The [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) $R_0 = \rho(FV^{-1})$, where $\rho$ is the spectral radius, is $R_0 = \rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$ with

    $$K_{\mathrm{loc}} = \beta\sigma\big(\xi(1-\theta)V_{22}^{-1}V_{11}^{-1} + \theta V_{33}^{-1}V_{11}^{-1}\big),$$

    $$K_{\mathrm{tr}} = \beta^*\sigma\big(\xi(1-\theta)MV_{22}^{-1}V_{11}^{-1} + \theta\varepsilon MV_{33}^{-1}V_{11}^{-1}\big).$$

5. Without mobility, that is for $M = 0$, if $\beta, \xi \ge 0$ and $0 \le \theta \le 1$, then $R_0 = \beta\big(\xi(1-\theta)/\gamma_A + \theta/\gamma_I\big)$.

See [SEAIR model on a weighted mobility graph](seair-model-on-a-weighted-mobility-graph.md) for the equations of the epidemic, [Spectral radii of the local and travel matrices of the SEAIR mobility model](spectral-radii-of-the-local-and-travel-matrices-of-the-seair-mobility-model.md) for $\rho(K_{\mathrm{loc}})$ and $\rho(K_{\mathrm{tr}})$, and [Infected classes of the SEAIR mobility model below the reproduction threshold](infected-classes-of-the-seair-mobility-model-below-the-reproduction-threshold.md) for $R_0 < 1$.

## Remarks

The source's claims beyond the statement above. The matrices $F$ and $V$ are the new-infection and transition matrices of the infected classes $(E, A, I)$ of the SEAIR model at its disease-free equilibrium $(N^*, 0, 0, 0, 0)$, where $N^*(x) > 0$ in every city $x$ and travel is balanced, $\omega(y,x)N^*(x) = \omega(x,y)N^*(y)$.

The matrices $V_{11}$, $V_{22}$ and $V_{33}$ have inverses that are entrywise nonnegative. Call $M$ irreducible if for any two different cities $x$ and $y$ a chain of positive weights leads from $y$ to $x$. If $M$ is irreducible, then $V_{11}^{-1}$ and $V_{22}^{-1}$ are entrywise positive, and so is $V_{33}^{-1}$ if $\varepsilon > 0$; for $\varepsilon = 0$ one has $V_{33} = \gamma_I I_n$. If $M$ is reducible, each of the three inverses has an entry $0$. For $n \ge 2$ and $M = 0$, for example, $V_{11} = \sigma I_n$ is reducible. This is not part of the formal statement.

The source's statement on the global stability of the disease-free equilibrium for $R_0 < 1$, which does not hold in general, is stated there as a modification of an earlier result for reaction–diffusion epidemic models on graphs, and its proof is omitted in the source (not read; unverified).

For $\beta, \xi, k \ge 0$ and $0 \le \theta, \varepsilon \le 1$, at the balanced disease-free equilibrium above, $K_{\mathrm{loc}}$ counts infections within cities and $K_{\mathrm{tr}}$ infections acquired while travelling. This is not part of the formal statement.

Lowering $\varepsilon$ shrinks the travel term: for $\beta, \xi, k \ge 0$ and $0 \le \theta \le 1$ no entry of $K_{\mathrm{tr}}$ increases, and neither does $\rho(K_{\mathrm{tr}})$, since $\varepsilon V_{33}^{-1} = \big((\gamma_I/\varepsilon) I_n + D_\omega - M\big)^{-1}$ for $\varepsilon > 0$. Local measures lower $\beta$. Staged response levels make $\beta$, $\omega$ and the removal rates $\gamma_A, \gamma_I$ piecewise constant in time, giving stage-wise reproduction numbers. This is not part of the formal statement.

## Proof sketch

Each $V_{ii}$ is a Z-matrix with positive column sums ($\sigma$, $\gamma_A$, $\gamma_I$, since the columns of $D_\omega - M$ sum to $0$), so it is a nonsingular M-matrix and $V_{ii}^{-1} \ge 0$ entrywise. All block rows of $FV^{-1}$ except the first are zero, so its nonzero eigenvalues are those of its first diagonal block

$$(\beta\xi I_n + \beta^*\xi M)V_{22}^{-1}(1-\theta)\sigma V_{11}^{-1} + (\beta I_n + \beta^*\varepsilon M)V_{33}^{-1}\theta\sigma V_{11}^{-1},$$

which is $K_{\mathrm{loc}} + K_{\mathrm{tr}}$. For $M = 0$ this block is $\beta\big(\xi(1-\theta)/\gamma_A + \theta/\gamma_I\big)I_n$.

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 2 (weighted network model and graph operators), Section 3 (next-generation matrix, reproduction number and Theorem 3.1), <https://doi.org/10.48550/arXiv.2008.08152>.

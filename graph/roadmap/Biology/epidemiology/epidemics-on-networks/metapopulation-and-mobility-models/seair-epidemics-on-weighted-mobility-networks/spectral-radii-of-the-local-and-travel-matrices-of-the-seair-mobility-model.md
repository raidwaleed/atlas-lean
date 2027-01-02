# Spectral radii of the local and travel matrices of the SEAIR mobility model

For finitely many cities with mobility weights $\omega(x,y)$, let $M = (\omega(x,y))$, let $D_\omega = \operatorname{diag}\big(\sum_y \omega(y,x)\big)$, let $I$ be the identity matrix, and put

$$V_{11} = \sigma I + D_\omega - M, \qquad V_{22} = \gamma_A I + D_\omega - M, \qquad V_{33} = \gamma_I I + \varepsilon(D_\omega - M),$$

$$K_{\mathrm{loc}} = \beta\sigma\big(\xi(1-\theta)V_{22}^{-1}V_{11}^{-1} + \theta V_{33}^{-1}V_{11}^{-1}\big),$$

$$K_{\mathrm{tr}} = k\beta\sigma\big(\xi(1-\theta)MV_{22}^{-1}V_{11}^{-1} + \theta\varepsilon MV_{33}^{-1}V_{11}^{-1}\big).$$

There are two cities with weights $\omega(x,y) \ge 0$ and $\omega(x,x) = 0$, populations $N^*(x) > 0$ with balanced travel $\omega(y,x)N^*(x) = \omega(x,y)N^*(y)$ for all $x, y$, and parameters $\beta, \xi \ge 0$, $\sigma, \gamma_A, \gamma_I > 0$, $0 \le \theta \le 1$, $0 \le \varepsilon \le 1$ and $k > 1$ such that

$$\rho(K_{\mathrm{loc}} + K_{\mathrm{tr}}) \ne \rho(K_{\mathrm{loc}}) + \rho(K_{\mathrm{tr}}),$$

where $\rho$ is the spectral radius.

See [Next-generation reproduction number of an SEAIR model on a weighted mobility graph](next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md) for $\rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$.

## Remarks

The source's claims beyond the statement above. The source's Eq. (3.1) states the matrix $K_{\mathrm{loc}} + K_{\mathrm{tr}}$ correctly but then splits its spectral radius into a sum of two spectral radii with $M$ placed between $V_{22}^{-1}$ (or $V_{33}^{-1}$) and $V_{11}^{-1}$, which is not equal to $\rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$ in general.

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 3 (next-generation matrix and reproduction number), <https://doi.org/10.48550/arXiv.2008.08152>.

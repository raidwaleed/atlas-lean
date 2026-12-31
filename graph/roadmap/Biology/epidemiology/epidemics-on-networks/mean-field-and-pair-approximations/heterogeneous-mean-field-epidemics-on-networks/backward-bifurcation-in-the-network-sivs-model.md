# Backward bifurcation in the network SIVS model with imperfect vaccination

Take the [network SIVS model with imperfect vaccination](network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md), with $R_0$, $R_1(k)$ and endemic equilibria as defined there. There are a number $n$ of degree classes and parameters of the model with $R_1(k) > 1$ for some $k$ and $R_0 < 1$ for which the model has two different endemic equilibria.

## Remarks

The source's claims beyond the statement above. The source gives sufficient conditions, in terms of further thresholds, for two endemic equilibria with $R_0 < 1$. With imperfect vaccination the bifurcation at $R_0 = 1$ can be backward, so reducing $R_0$ just below $1$ need not eradicate the infection.

With several degree classes, the function $f$ of the page on the model can have three roots in $(0, 1)$ when $R_0 > 1$, so there can be more than one endemic equilibrium if $R_1(k) > 1$ for some $k$. This is not part of the formal statement.

See [Threshold dynamics of the network SIVS model with imperfect vaccination](threshold-dynamics-of-the-network-sivs-model-with-imperfect-vaccination.md).

## Proof sketch

Take $n = 1$, $P(1) = 1$, $\beta_S(1) = 7$, $\beta_V(1) = 1$, $\varphi_1 = 1$, $\phi = 1/7$ and $\gamma = 2$. Then $R_0 = 7/8$ and $R_1(1) = 3$, and the function $f$ of the page on the model has the two roots $1/7$ and $2/7$ in $(0, 1)$. By item 3 of that page they belong to two different endemic equilibria.

## Sources

- W. Lv, Q. Ke, K. Li, "Dynamical analysis and control strategies of an SIVS epidemic model with imperfect vaccination on scale-free networks", *Nonlinear Dynamics* 99 (2020) 1507–1523, model (1), Section 3.1 (Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A. <https://doi.org/10.1007/s11071-019-05371-1> (PMC7089206).

# Sufficient conditions for absolute concentration robustness in the steady-state ideal

Let $(G,\kappa)$ be a mass-action system with species $X_1,\dots,X_n$, finitely many reactions with real rate constants $\kappa_r$, and ODEs $\dot x=f_\kappa(x)$, and let $I=I(G,\kappa)\subseteq\mathbb R[x]$ be its steady-state ideal, as in [Ideal-theoretic characterization of absolute concentration robustness](ideal-theoretic-characterization-of-absolute-concentration-robustness.md). Assume that every solution of $\dot x=f_\kappa(x)$ that starts in the nonnegative orthant stays there as long as it exists.

Each of the following conditions implies that $(G,\kappa)$ has absolute concentration robustness (ACR) in $X_i$:

1. $x_i-\alpha\in I$ for some $\alpha>0$;
2. $x_i-\alpha\in I:(x_1\cdots x_n)^\infty$ (saturation) for some $\alpha>0$, that is, $(x_1\cdots x_n)^m(x_i-\alpha)\in I$ for some $m\ge0$;
3. some polynomial $g\in I\cap\mathbb R[x_i]$ has exactly one positive root.

See [Absolute concentration robustness in the network B → A, 2A + B → A + 2B](absolute-concentration-robustness-not-detected-by-the-steady-state-ideal.md).

## Remarks

**All real rate constants.** The sufficient conditions also hold for all real rate constants and without the assumption on the solutions; the source states them for positive rate constants only (not read; unverified). So ACR in $X_i$ holds if (1) $x_i-\alpha\in I$ for some $\alpha>0$; or (2) $x_i-\alpha\in I:(x_1\cdots x_n)^\infty$ (saturation) for some real $\alpha$; or (3) some $g\in I\cap\mathbb R[x_i]$ has a unique positive root. The reason is that ACR speaks only of the positive zeros of $f_\kappa$, and every polynomial in $I$ vanishes there. At such a point, (1) gives $x_i=\alpha$; (2) gives the same, since $x_1\cdots x_n\neq0$, so for $\alpha\le0$ there is no positive steady state, and ACR holds by the definition; and under (3) $x_i$ is the only positive root of $g$. An example in which the assumption fails is under Remarks on [Ideal-theoretic characterization of absolute concentration robustness](ideal-theoretic-characterization-of-absolute-concentration-robustness.md). The assumption on the solutions holds if all $\kappa_r\ge0$.

The source's claims beyond the statement above.

Examples show none of these conditions is necessary, so membership tests in $I$ or its saturation are incomplete deciders.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, N. Meshkat, M. Pérez Millán, A. Shiu, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Section 3 (Proposition 3.8), <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078) (not read; unverified).

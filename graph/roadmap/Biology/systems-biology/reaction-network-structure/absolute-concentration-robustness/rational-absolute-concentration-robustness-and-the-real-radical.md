# Rational absolute concentration robustness and the real radical

Let $(G,\kappa)$ be a mass-action system with species $X_1,\dots,X_n$, finitely many reactions and positive rational rate constants $\kappa\in\mathbb Q^r_{>0}$, let $J=J(G,\kappa)\subseteq\mathbb Q[x,z]$ be the positive-restriction ideal of [Positive-restriction ideal and positive steady states](positive-restriction-ideal-and-positive-steady-states.md), and let $\alpha\in\mathbb Q_{>0}$. The real radical $\sqrt[\mathbb R]{J}$ is the set of the polynomials $p\in\mathbb Q[x,z]$ such that $p^{2m}+\sigma\in J$ for some integer $m\ge0$ and some sum of squares $\sigma$ of polynomials in $\mathbb Q[x,z]$.

**Theorem.** $(G,\kappa)$ has absolute concentration robustness (ACR) in $X_i$ with ACR-value $\alpha$, in the sense of [Ideal-theoretic characterization of absolute concentration robustness](ideal-theoretic-characterization-of-absolute-concentration-robustness.md), if and only if $x_i-\alpha$ vanishes on $V_{>0}(I)$, the set of the positive steady states of $(G,\kappa)$, if and only if $x_i-\alpha\in\sqrt[\mathbb R]{J(G,\kappa)}$.

## Depends on

- [Ideal-theoretic characterization of absolute concentration robustness](ideal-theoretic-characterization-of-absolute-concentration-robustness.md)
- [Positive-restriction ideal and positive steady states](positive-restriction-ideal-and-positive-steady-states.md)

## Proof depends on

None.

## Expansion

Real radicals are hard to compute in general.

By the projection to the positive steady states, a polynomial in $\mathbb R[x]$ vanishes on all positive steady states if and only if it vanishes on $V_{\mathbb R}(J)$; the Real Nullstellensatz identifies the polynomials in $\mathbb Q[x,z]$ that vanish on $V_{\mathbb R}(J)$ with the real radical $\sqrt[\mathbb R]J$. This is why $\alpha$ is taken rational: for irrational $\alpha$ the polynomial $x_i-\alpha$ is not in $\mathbb Q[x,z]$. If the ACR-value in $X_i$ is an irrational algebraic number, the real radical contains its minimal polynomial over $\mathbb Q$, evaluated at $x_i$.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, N. Meshkat, M. Pérez Millán, A. Shiu, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Section 3 (Propositions 3.7, 3.22), <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078) (not read; unverified).

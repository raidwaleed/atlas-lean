# Positive-restriction ideal and positive steady states

Let $(G,\kappa)$ be a mass-action system with species $X_1,\dots,X_n$, finitely many reactions and ODEs $\dot x=f_\kappa(x)$, as in [Ideal-theoretic characterization of absolute concentration robustness](ideal-theoretic-characterization-of-absolute-concentration-robustness.md), with positive rational rate constants $\kappa\in\mathbb Q^r_{>0}$. Its **positive-restriction ideal** is

$$J(G,\kappa)=\big\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n,\ x_1z_1^2-1,\dots,x_nz_n^2-1\big\rangle\subseteq\mathbb Q[x,z],$$

with $x=(x_1,\dots,x_n)$ and $z=(z_1,\dots,z_n)$. Let $V_{\mathbb R}(J)\subseteq\mathbb R^{2n}$ be its real zero set. The projection $(x;z)\mapsto x$ maps $V_{\mathbb R}(J)$ onto the set of the positive steady states of $(G,\kappa)$, that is, the points $x\in\mathbb R^n_{>0}$ with $f_\kappa(x)=0$, and exactly $2^n$ points of $V_{\mathbb R}(J)$ lie over each positive steady state.

See [Rational absolute concentration robustness and the real radical](rational-absolute-concentration-robustness-and-the-real-radical.md) and [Membership test for absolute concentration robustness](membership-test-for-absolute-concentration-robustness.md).

## Proof sketch

Every positive steady state $x$ lifts to the $2^n$ real points of $V_{\mathbb R}(J)$ with $z_i=\pm x_i^{-1/2}$.

## Remarks

The source's claims beyond the statement above.

The projection is a real Rabinowitsch trick.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, N. Meshkat, M. Pérez Millán, A. Shiu, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Section 3 (Lemma 3.20), <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078) (not read; unverified).

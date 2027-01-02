# Ideal-theoretic characterization of absolute concentration robustness

Let $(G,\kappa)$ be a mass-action system with species $X_1,\dots,X_n$, finitely many reactions $y_r\to y_r'$ with real rate constants $\kappa_r$, and ODEs $\dot x=f_\kappa(x)$, where $f_\kappa$ is the [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

$$f_\kappa(x)=\sum_r\kappa_r\,x_1^{y_{r,1}}\cdots x_n^{y_{r,n}}\,(y_r'-y_r).$$

Assume that every solution of $\dot x=f_\kappa(x)$ that starts in the nonnegative orthant stays there as long as it exists.

The **steady-state ideal** of the system is $I(G,\kappa)=\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n\rangle\subseteq\mathbb R[x]$ and its positive steady-state locus is $V_{>0}(I)=\{x\in\mathbb R^n_{>0}: f_\kappa(x)=0\}$. The system has **absolute concentration robustness (ACR)** in $X_i$ with ACR-value $\alpha>0$ if $x^*_i=\alpha$ for every positive steady state $x^*$ (Shinar-Feinberg), and it has ACR in $X_i$ if this holds for some $\alpha>0$. By this definition a system without positive steady states has ACR in $X_i$.

Let $\mathcal I\subseteq\mathbb R[x]$ be the vanishing ideal of $V_{>0}(I)$, that is, the ideal of the polynomials that vanish at every point of $V_{>0}(I)$, and let $Z\subseteq\mathbb R^n$ be the real zero set of $\mathcal I$.

**Basic criterion.** The following are equivalent:

1. $(G,\kappa)$ has ACR in $X_i$;
2. $x_i-\alpha\in\mathcal I$ for some $\alpha>0$;
3. $Z$ lies in the hyperplane $\{x_i=\alpha\}$ for some $\alpha>0$;
4. for some $\alpha>0$, every connected component of $Z$ lies in the hyperplane $\{x_i=\alpha\}$.

See [Sufficient conditions for absolute concentration robustness in the steady-state ideal](sufficient-conditions-for-absolute-concentration-robustness.md), [Rational absolute concentration robustness and the real radical](rational-absolute-concentration-robustness-and-the-real-radical.md), [Membership test for absolute concentration robustness](membership-test-for-absolute-concentration-robustness.md) and [Multiplier criteria for absolute concentration robustness and a planned Gröbner-cover search](groebner-cover-procedure-for-zero-divisor-absolute-concentration-robustness.md).

## Remarks

The assumption on the solutions holds if all $\kappa_r\ge0$.

**All real rate constants.** The basic criterion also holds for all real rate constants and without the assumption on the solutions; the source states it for positive rate constants only (not read; unverified). With the steady-state ideal, $V_{>0}(I)$ and ACR defined as above, $(G,\kappa)$ has ACR in $X_i$ iff $x_i-\alpha$ lies in the vanishing ideal of $V_{>0}(I)$ for some $\alpha>0$; equivalently iff $V_{\mathbb R}$ of the positive part, the set $Z$, lies in the hyperplane $\{x_i=\alpha\}$, iff every real connected component of that real variety does.

The reason is that the definition of ACR and the criterion speak only of the positive zeros of $f_\kappa$, and the proof uses nothing else. Fix $\alpha>0$. If $x_i=\alpha$ on $V_{>0}(I)$, then $x_i-\alpha\in\mathcal I$, and so $x_i=\alpha$ on $Z$. Conversely, $V_{>0}(I)\subseteq Z$. Since $Z$ is the union of its connected components, $Z$ lies in the hyperplane if and only if each of them does. If $V_{>0}(I)$ is empty, then $\mathcal I=\mathbb R[x]$ and $Z$ is empty, and all the conditions hold for every $\alpha>0$.

For example, the reactions $0\to X_1$ with rate constant $-1$ and $X_1\to2X_1$ with rate constant $1$ give $f_\kappa(x)=x_1-1$: the only positive steady state is $1$, so the system has ACR in $X_1$ with ACR-value $1$. But $f_\kappa(0)=-1$, so the solution that starts at $0$ leaves the nonnegative orthant.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, N. Meshkat, M. Pérez Millán, A. Shiu, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Section 2.4 (Proposition 2.15) and Section 5 (Proposition 5.2, Corollary 5.3), <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).

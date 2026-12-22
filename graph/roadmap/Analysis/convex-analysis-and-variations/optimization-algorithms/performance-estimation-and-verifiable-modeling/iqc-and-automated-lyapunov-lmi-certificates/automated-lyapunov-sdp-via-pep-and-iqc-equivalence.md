# Equivalence of automated Lyapunov SDP verification and one-step PEP

For a stationary first-order method on $\mathcal{F}_{\mu, L}(H)$ ($0 \le \mu < L < \infty$) and a fixed contraction factor $\rho \in (0, 1]$, feasibility of a single-step dual PEP / IQC linear matrix inequality certifies that a quadratic-plus-objective Lyapunov function $V_k$ satisfies $V_{k+1} \le \rho^2 V_k$ over all $f \in \mathcal{F}_{\mu, L}(H)$ with a minimizer. The two are equivalent when the one-step performance-estimation program is exact and its dual attains the value without a gap.

Let $0 \le \mu < L < \infty$, let $\rho \in (0, 1]$, and consider a stationary $p$-state Lur'e first-order method $G = (A, B, C, D)$ acting on $f \in \mathcal{F}_{\mu, L}(H)$ (with $\dim H \ge p + 2$). Each $f$ comes with a minimizer $x_\star$ (for $\mu = 0$, only functions that attain their minimum are considered, with one minimizer specified). Suppose that the step of the method is well defined and that the method has an equilibrium state $\xi_\star$ for $x_\star$. The step evaluates the gradient at the output $y_k$ of the method. Let $x_k$ be a point read off the state by a fixed linear map, $x_k = (E \otimes I_H)\,\xi_k$ with $E \in \mathbb{R}^{1 \times p}$ and $(E \otimes I_H)\,\xi_\star = x_\star$, for example the component of the state that holds the iterate; it may differ from $y_k$. Consider the Taylor–Van Scoy–Lessard family of quadratic-plus-objective candidate Lyapunov functions

$$
V(\xi_k, f) := c\bigl(f(x_k) - f(x_\star)\bigr) + \left\langle \begin{pmatrix} \xi_k - \xi_\star \\ \nabla f(x_k) \end{pmatrix},\; (P \otimes I_H)\begin{pmatrix} \xi_k - \xi_\star \\ \nabla f(x_k) \end{pmatrix} \right\rangle,
$$

with $P \in \mathbb{S}^{p+1}_+$ and $c \ge 0$ (not both zero, so $V(\xi_k, f) \ge 0$ for every $f \in \mathcal{F}_{\mu, L}(H)$ and $V(\xi_\star, f) = 0$). Fix such a pair $(P, c)$ and consider two statements:

1. **Universal one-step contraction:** For every $f \in \mathcal{F}_{\mu, L}(H)$ with minimizer $x_\star$ and every state $\xi_k \in H^p$, the algorithm satisfies $V(\xi_{k+1}, f) \le \rho^2 V(\xi_k, f)$.
2. **Feasibility of the Lyapunov SDP:** The dual of the one-step potential PEP—equivalently an IQC-style LMI in the variables $(P, c, \lambda)$ with $\lambda_{ij} \ge 0$ on the $\mathcal{F}_{\mu, L}$ interpolation inequalities among the points evaluated in one step, $x_\star$, $x_k$, $y_k$ and $x_{k+1}$—is feasible with this $(P, c)$.

Statement 2 implies statement 1. Conversely, statement 1 implies statement 2, with the same $(P, c)$, if the one-step lift is exact, that is, if it keeps the value of the program, and if this finite value is attained in the dual without a gap. The duality holds when the primal program satisfies Slater's condition.

In particular, holding $\rho$ fixed makes the joint search for *both* the Lyapunov parameters $(P, c)$ and the proof multipliers $\lambda$ a single convex SDP. Proof follows from exactness of the one-step PEP SDP (without dimension relaxation for $\dim H \ge p + 2$) together with strong SDP duality under Slater's condition.

## Depends on

- [Potential-function and Lyapunov PEP formulation](../performance-estimation-semidefinite-framework/lyapunov-and-potential-function-pep-formulation.md)
- [Strong SDP duality and completeness of sum-of-squares PEP certificates](../performance-estimation-semidefinite-framework/strong-sdp-duality-and-completeness-of-sos-certificates.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Proof depends on

- [Strong SDP duality and completeness of sum-of-squares PEP certificates](../performance-estimation-semidefinite-framework/strong-sdp-duality-and-completeness-of-sos-certificates.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- A. Taylor, B. Van Scoy, and L. Lessard, "Lyapunov functions for first-order methods: tight automated convergence guarantees," *Proceedings of the 35th International Conference on Machine Learning (ICML 2018)*, PMLR 80:4897–4906, 2018, Section 3, Lemma 2 (Section 4.1) and Theorem 5 (Section 4.2, proved in Section 5), the lemma and the theorem stated there for $0 < \mu \le L$; this page takes $\mu < L$, allows $\mu = 0$ as well, and separates the two implications with what each needs, [PMLR v80](https://proceedings.mlr.press/v80/taylor18a.html).

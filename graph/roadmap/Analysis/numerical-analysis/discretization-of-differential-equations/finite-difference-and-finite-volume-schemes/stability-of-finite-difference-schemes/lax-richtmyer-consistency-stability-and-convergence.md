# Stability of a linear scheme

Let $\mathcal B$ be a real or complex Banach space, let $\{S_k\}_{0 < k \le k_0}$, $k_0 > 0$, be a [linear scheme](linear-one-step-scheme-on-a-banach-space.md) on $\mathcal B$, and let $T > 0$. The scheme is called stable on $[0, T]$ when there are $\tau \in (0, k_0]$ and a constant $C$ such that

$$
\|S_k^n\| \le C \qquad \text{for all } k \in (0, \tau) \text{ and all integers } n \ge 0 \text{ with } nk \le T .
$$

See [consistency](consistency-of-a-linear-scheme.md) and [convergence](convergence-of-a-linear-scheme.md) for the notions that compare a scheme with a [well-posed linear initial value problem](well-posed-linear-initial-value-problem.md).

## Remarks

- Stability, like consistency and convergence, concerns only small time steps: the operators $S_k$ with $k \ge \tau$ are not restricted.
- Stability refers only to the scheme and to $T$, not to a problem that the scheme approximates.
- Stability, consistency and convergence all depend on the norm of $\mathcal B$. For instance, the same difference formula can be stable on one Banach space of grid functions and unstable on another.

These remarks are not part of the definition.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the definition of stability (4.2.8) and the remarks after Theorem 4.2. The source's treatment is explicitly sketchy and defers rigor to Richtmyer and Morton. This page requires the bound only for steps below some $\tau > 0$, as the source's remark that the theory concerns the limit in which $t$ is fixed and $k \to 0$ suggests; the source's (4.2.8) asks it for all steps, and convergence alone cannot give a bound for steps bounded away from $0$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

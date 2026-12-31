# Consistency of a linear scheme

Let $\mathcal B$ be a real or complex Banach space, let $\{E(t)\}_{0 \le t \le T}$, $T > 0$, be a [well-posed linear initial value problem](well-posed-linear-initial-value-problem.md) on $\mathcal B$, and let $\{S_k\}_{0 < k \le k_0}$, $k_0 > 0$, be a [linear scheme](linear-one-step-scheme-on-a-banach-space.md) on $\mathcal B$. The scheme is called consistent with the problem when there is a dense linear subspace $\mathcal D \subseteq \mathcal B$ with $E(t)\mathcal D \subseteq \mathcal D$ for every $t \in [0, T]$ such that for every $u_0 \in \mathcal D$

$$
\sup_{0 \le t \le T - k} \frac{\|E(t + k)u_0 - S_k E(t) u_0\|}{k} \to 0 \qquad \text{as } k \to 0^+ .
$$

See [Consistency of order p of a linear scheme](consistency-of-order-p-of-a-linear-scheme.md) for the notion with a rate, and [Stability of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md) and [Convergence of a linear scheme](convergence-of-a-linear-scheme.md) for the other notions of the theory.

## Remarks

The supremum is considered for $0 < k \le \min(k_0, T)$. It involves one step of the scheme from the exact solution at time $t$, and the limit is taken for each $u_0$ separately. This is not part of the definition.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the definition of consistency (4.2.4). This page asks for it on a dense invariant set of initial data, as the source's remark that the operator need only be defined on a dense subset indicates, and uniformly in $t$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

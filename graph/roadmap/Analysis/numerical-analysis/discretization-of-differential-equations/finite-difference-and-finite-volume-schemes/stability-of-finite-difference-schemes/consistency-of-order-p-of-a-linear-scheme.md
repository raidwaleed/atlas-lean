# Consistency of order p of a linear scheme

Let $\mathcal B$ be a real or complex Banach space, let $\{E(t)\}_{0 \le t \le T}$, $T > 0$, be a [well-posed linear initial value problem](well-posed-linear-initial-value-problem.md) on $\mathcal B$, and let $\{S_k\}_{0 < k \le k_0}$, $k_0 > 0$, be a [linear scheme](linear-one-step-scheme-on-a-banach-space.md) on $\mathcal B$. Let $p > 0$ be a real number. The scheme is called consistent of order $p$ with the problem when there is a dense linear subspace $\mathcal D \subseteq \mathcal B$ with $E(t)\mathcal D \subseteq \mathcal D$ for every $t \in [0, T]$ such that for every $u_0 \in \mathcal D$

$$
\sup_{0 \le t \le T - k} \frac{\|E(t + k)u_0 - S_k E(t) u_0\|}{k} = O(k^p) \qquad \text{as } k \to 0^+ .
$$

That is, for every $u_0 \in \mathcal D$ there is a constant $C$, which may depend on $u_0$, such that for all sufficiently small $k > 0$ the supremum is at most $C k^p$.

See [Consistency of a linear scheme](consistency-of-a-linear-scheme.md) for the notion without a rate.

## Remarks

A scheme that is consistent of order $p$ is consistent, with the same subspace $\mathcal D$, because $k^p \to 0$ as $k \to 0^+$. This is not part of the definition.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the definition of the order of accuracy (4.2.4). This page asks for it on a dense invariant set of initial data, as the source's remark that the operator need only be defined on a dense subset indicates, and uniformly in $t$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

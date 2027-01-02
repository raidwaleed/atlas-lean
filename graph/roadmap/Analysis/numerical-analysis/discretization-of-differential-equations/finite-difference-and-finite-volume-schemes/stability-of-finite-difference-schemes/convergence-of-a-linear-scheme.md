# Convergence of a linear scheme

Let $\mathcal B$ be a real or complex Banach space, let $\{E(t)\}_{0 \le t \le T}$, $T > 0$, be a [well-posed linear initial value problem](well-posed-linear-initial-value-problem.md) on $\mathcal B$, and let $\{S_k\}_{0 < k \le k_0}$, $k_0 > 0$, be a [linear scheme](linear-one-step-scheme-on-a-banach-space.md) on $\mathcal B$. The scheme is called convergent to the problem when for every $u_0 \in \mathcal B$, every $t \in [0, T]$, every sequence of time steps $k_j \in (0, k_0]$ with $k_j \to 0$ and every sequence of integers $n_j \ge 0$ with $n_j k_j \to t$,

$$
\|S_{k_j}^{n_j} u_0 - E(t)u_0\| \to 0 \qquad \text{as } j \to \infty .
$$

See [Stability of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md) for the boundedness of the powers $S_k^n$, and the [Lax equivalence theorem](lax-equivalence-theorem.md) for the relation between the two notions.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the definition of convergence (4.2.7). This page asks for convergence along all sequences with $n_j k_j \to t$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

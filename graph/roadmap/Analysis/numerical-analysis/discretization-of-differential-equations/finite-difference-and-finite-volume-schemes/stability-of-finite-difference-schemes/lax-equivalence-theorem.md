# Lax equivalence theorem

Let $\{S_k\}$ be a [linear scheme](linear-one-step-scheme-on-a-banach-space.md) on a Banach space $\mathcal B$ that is [consistent](consistency-of-a-linear-scheme.md) with a [well-posed linear initial value problem](well-posed-linear-initial-value-problem.md) $\{E(t)\}_{0 \le t \le T}$, $T > 0$, on $\mathcal B$. Below, $\mathcal D$ is a dense subspace as in the definition of consistency, and in part 2 one as in the definition of consistency of order $p$.

1. The scheme is [convergent](convergence-of-a-linear-scheme.md) if and only if it is [stable](lax-richtmyer-consistency-stability-and-convergence.md) on $[0, T]$.
2. If it is stable on $[0, T]$ and [consistent of order $p$](consistency-of-order-p-of-a-linear-scheme.md) for a real number $p > 0$, then for every $u_0 \in \mathcal D$ the error is $\|S_k^n u_0 - E(nk)u_0\| = O(k^p)$ as $k \to 0$, uniformly for $0 \le nk \le T$.

For stability implies convergence, write $S_k^n u_0 - E(nk)u_0 = \sum_{m=0}^{n-1} S_k^{n-1-m}\bigl(S_k E(mk) - E((m+1)k)\bigr)u_0$, bound each term with stability and consistency for $u_0 \in \mathcal D$ (there are $n \le T/k$ terms, each of norm at most $C$ times the local error), which also gives part 2, with the explicit bound $C\,K(u_0)\,T\,k^p$ when the local error is at most $K(u_0)\,k^{p+1}$ for $0 < k < \tau$, and extend to all $u_0$ by density, using the uniform bounds on $S_k^n$ and $E(t)$ and the continuity of $t \mapsto E(t)u_0$. On the subsequence with $n_j k_j > T$, if it is infinite (possible only for $t = T$), put $m_j = \lfloor T/k_j \rfloor$ and $r_j = n_j - m_j$. Then $r_j k_j \to 0$, so for all large $j$ we have $k_j < \tau$ and $r_j k_j \le T$, hence $\|S_{k_j}^{r_j}\| \le C$. The argument above gives $S_{k_j}^{m_j} u_0 \to E(T)u_0$ and $S_{k_j}^{r_j} v \to v$ for every fixed $v$, and the bound on $S_{k_j}^{r_j}$, applied to $S_{k_j}^{m_j} u_0 - E(T)u_0$, gives $S_{k_j}^{n_j} u_0 \to E(T)u_0$. For the converse, suppose the scheme is convergent but not stable. Then for every $\tau$ the norms are unbounded, so there are $k_j \to 0$ and $n_j$ with $n_j k_j \le T$ and $\|S_{k_j}^{n_j}\| \to \infty$; after passing to a subsequence, $n_j k_j \to t \in [0, T]$. Convergence makes $(S_{k_j}^{n_j} u_0)_j$ convergent, hence bounded, for every $u_0 \in \mathcal B$, and the uniform boundedness principle bounds $\|S_{k_j}^{n_j}\|$, a contradiction.

## Depends on

- [Well-posed linear initial value problem](well-posed-linear-initial-value-problem.md)
- [Linear one-step scheme on a Banach space](linear-one-step-scheme-on-a-banach-space.md)
- [Consistency of a linear scheme](consistency-of-a-linear-scheme.md)
- [Consistency of order p of a linear scheme](consistency-of-order-p-of-a-linear-scheme.md)
- [Convergence of a linear scheme](convergence-of-a-linear-scheme.md)
- [Stability of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md)

## Proof depends on

- [Uniform boundedness principle](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Related topics

- [Consistency and stability imply convergence](../../numerical-boundary-value-problems/consistency-and-stability-imply-convergence.md): the stationary counterpart.
- [Dahlquist equivalence theorem](../../linear-multistep-methods/dahlquist-equivalence-theorem.md): the counterpart for linear multistep methods, valid for nonlinear equations as well.
- [Nonconvergence of schemes violating the CFL condition](../nonconvergence-of-schemes-violating-the-cfl-condition.md)

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2, Theorem 4.1 (Lax equivalence theorem) and Theorem 4.2 (global accuracy: a convergent method of order of accuracy $p$ has error $O(k^p)$ uniformly for $t \in [0, T]$, under additional smoothness assumptions the source does not spell out, here the order-$p$ consistency on $\mathcal D$). The source leaves both proofs unwritten and refers to Richtmyer and Morton; the outline above is the classical argument. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 6, "Lax Equivalence Theorem: consistency + stability ⟺ convergence" and the global error statement. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec6/>

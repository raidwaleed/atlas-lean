# Robust Scheffé test between two distributions

Let $q_0,q_1,p$ be probability distributions on a finite set $X$, let $A=\{x : q_1(x) < q_0(x)\}$ be the *Scheffé set* of $q_0$ and $q_1$, and let $d_{TV}(\mu,\nu)=\max_{B\subseteq X}|\mu(B)-\nu(B)|$ be the [total variation distance](../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md). Let $x_1,\dots,x_n$ be independent observations, $n\ge0$, each with law $p$, and let $\hat\mu_n(A)$ be the fraction of them that lie in $A$, with $\hat\mu_0(A)=0$. The *Scheffé test* favours $q_1$ when

$$
\hat\mu_n(A)<\frac{q_0(A)+q_1(A)}2
$$

and favours $q_0$ otherwise. If $\gamma\ge0$ and

$$
d_{TV}(p,q_0)+\gamma\le\frac{d_{TV}(q_0,q_1)}2,
$$

then the test favours $q_1$ with probability at most $e^{-2n\gamma^2}$.

See [Scheffé's identity for total variation on a finite set](scheffe-identity-for-total-variation.md) for the value of $d_{TV}(q_0,q_1)$ in terms of $A$.

## Proof sketch

For $n=0$ the bound is $1$. Let $n\ge1$. The mean of $\hat\mu_n(A)$ is $p(A)\ge q_0(A)-d_{TV}(p,q_0)$. Since $q_0(A)-q_1(A)=d_{TV}(q_0,q_1)$, the hypothesis shows that $p(A)$ is at least $\gamma$ above the midpoint. So the test favours $q_1$ only if $\hat\mu_n(A)$ falls at least $\gamma$ below its mean, and [Hoeffding's inequality](../../../concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md) bounds the probability of this by $e^{-2n\gamma^2}$.

## Sources

- Luc Devroye and Gábor Lugosi, "Combinatorial Methods in Density Estimation", Springer, 2001.

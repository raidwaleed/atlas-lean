# A common weak limit in both time directions for a unitary group

Let $H$ be a separable complex Hilbert space, let $(U_t)_{t\in\mathbb R}$ be unitary operators on $H$ with $U_{s+t}=U_sU_t$ for all $s,t\in\mathbb R$, and let $f\in H$. Suppose that $U_tf$ does not converge weakly to $0$ for $t\to+\infty$. Then there are a vector $\psi\ne0$ in $H$ and real numbers $s_k\to+\infty$ such that

$$
U_{s_k}f\to\psi\qquad\text{and}\qquad U_{-s_k}f\to\psi\qquad\text{weakly.}
$$

For a flow $(\varphi_t)$ that preserves a probability measure $\mu$ with separable $L^2(\mu)$ this applies to $U_tf=f\circ\varphi_t$ on $L^2(\mu)$. The space $L^2(\mu)$ is separable, for example, if $\mu$ has a smooth density on a closed manifold. If $\int f\,d\mu=0$, then $\int\psi\,d\mu=0$, so $\psi$ is not constant.

## Depends on

None.

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../Analysis/hilbert-spaces/riesz-representation-hilbert.md), for the limit operator of a diagonal subsequence

## Expansion

Compare the statement and its proof with the lemma in the article cited below.

## Sources

- M. Babillot, *On the mixing property for hyperbolic systems*, Israel Journal of Mathematics 129 (2002), 61–76 (not read; unverified), for a lemma of this kind.

The statement in this form and its proof are derived here.

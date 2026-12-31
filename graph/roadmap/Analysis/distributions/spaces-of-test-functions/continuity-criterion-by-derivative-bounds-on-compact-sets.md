# Continuity criterion for distributions by derivative bounds on compact sets

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be open, and let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$. Let $\mathcal{D}(\Omega)$ be the space of the smooth functions $\varphi : \mathbb{R}^n \to \mathbb{K}$ whose closed support is a compact subset of $\Omega$, with the [LF topology](variable-order-test-function-neighbourhoods.md). For a compact set $K \subseteq \Omega$ let $\mathcal{D}_K$ be the space of those $\varphi \in \mathcal{D}(\Omega)$ whose closed support lies in $K$. For an integer $N \ge 0$ put

$$
p_N(\varphi) = \sum_{|\alpha| \le N} \ \sup_{x \in \mathbb{R}^n} |\partial^\alpha \varphi(x)| ,
$$

where $\alpha$ runs over the multi-indices $\alpha \in \mathbb{N}^n$ of order $|\alpha| = \alpha_1 + \dots + \alpha_n$ at most $N$.

For a $\mathbb{K}$-linear map $u : \mathcal{D}(\Omega) \to \mathbb{K}$ the following are equivalent:

1. $u$ is continuous, that is, $u$ is a distribution on $\Omega$;
2. for every compact set $K \subseteq \Omega$ there are an integer $N \ge 0$ and a real number $C \ge 0$ such that $|u(\varphi)| \le C\, p_N(\varphi)$ for every $\varphi \in \mathcal{D}_K$;
3. for every compact set $K \subseteq \Omega$ and every sequence $(\varphi_j)$ in $\mathcal{D}_K$ such that $\partial^\alpha \varphi_j \to 0$ uniformly for each multi-index $\alpha$, one has $u(\varphi_j) \to 0$.

The numbers $N$ and $C$ may depend on $K$.

## Expansion

Give each $\mathcal{D}_K$ the topology of uniform convergence of every derivative, which the seminorms $p_0 \le p_1 \le \dots$ define. The LF topology is the finest locally convex vector topology on $\mathcal{D}(\Omega)$ for which the inclusions $\mathcal{D}_K \to \mathcal{D}(\Omega)$ are continuous. If $\varphi \in \mathcal{D}_K$ and $p_N(\varphi) = 0$, then $\varphi = 0$, because $p_N(\varphi) \ge \sup |\varphi|$.

*From 1 to 2.* Let $K \subseteq \Omega$ be compact. The restriction of $u$ to $\mathcal{D}_K$ is continuous, so $|u| < 1$ on a neighbourhood of $0$ in $\mathcal{D}_K$. Since the seminorms increase with $N$, this neighbourhood contains $\{\varphi \in \mathcal{D}_K : p_N(\varphi) < r\}$ for some $N \ge 0$ and $r > 0$. For $\varphi \in \mathcal{D}_K$ with $\varphi \ne 0$ the function $r \varphi / (2 p_N(\varphi))$ is in this set, so $|u(\varphi)| \le (2/r)\, p_N(\varphi)$. For $\varphi = 0$ both sides are $0$.

*From 2 to 1.* The function $q(\varphi) = |u(\varphi)|$ is a seminorm on $\mathcal{D}(\Omega)$. Let $\sigma$ be the locally convex vector topology that $q$ defines. By 2, for every compact $K \subseteq \Omega$ there are $N$ and $C$ with $q(\varphi - \psi) \le C\, p_N(\varphi - \psi)$ for all $\varphi, \psi \in \mathcal{D}_K$, so the inclusion of $\mathcal{D}_K$ into $\mathcal{D}(\Omega)$ with the topology $\sigma$ is continuous. Hence every open set of $\sigma$ is open in the LF topology. The map $u$ is continuous for $\sigma$, because $|u(\varphi) - u(\psi)| = q(\varphi - \psi)$, and so it is continuous for the LF topology.

*From 2 to 3.* If $(\varphi_j)$ is as in 3, then $p_N(\varphi_j) \to 0$ for every $N$, and 2 gives $u(\varphi_j) \to 0$.

*From 3 to 2.* Suppose that 2 fails for a compact set $K \subseteq \Omega$. Then for every integer $N \ge 1$ there is $\varphi_N \in \mathcal{D}_K$ with $|u(\varphi_N)| > N p_N(\varphi_N)$. In particular $u(\varphi_N) \ne 0$. Put $\psi_N = \varphi_N / u(\varphi_N)$. Then $\psi_N \in \mathcal{D}_K$, $u(\psi_N) = 1$ and $p_N(\psi_N) < 1/N$. For each multi-index $\alpha$ and all $N \ge \max(1, |\alpha|)$ this gives $\sup |\partial^\alpha \psi_N| < 1/N$. So $\partial^\alpha \psi_N \to 0$ uniformly for each $\alpha$, while $u(\psi_N) = 1$ for all $N$, against 3.

This is the proof, and it is not part of the statement.

- Source-check: look in Rudin's book for the characterisation of the continuous linear functionals on the space of test functions, compare the statement with it and give the place.

## Depends on

- [Variable-order neighbourhoods in the space of test functions](variable-order-test-function-neighbourhoods.md): the LF topology and the topology of $\mathcal{D}_K$.

## Proof depends on

- [Neighbourhoods through finitely many seminorms](../../../Topology/topological-modules/topologies-defined-by-seminorms/neighbourhoods-through-finitely-many-seminorms.md)

## Sources

- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991 (not read; unverified).

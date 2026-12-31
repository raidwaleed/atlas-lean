# Sequential completeness of the space of distributions

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be open, and let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$. Let $\mathcal{D}(\Omega)$ be the space of the smooth functions $\varphi : \mathbb{R}^n \to \mathbb{K}$ whose closed support is a compact subset of $\Omega$, with the [LF topology](variable-order-test-function-neighbourhoods.md). A distribution on $\Omega$ is a continuous $\mathbb{K}$-linear map $\mathcal{D}(\Omega) \to \mathbb{K}$, and $\mathcal{D}'(\Omega)$ is the space of all distributions on $\Omega$.

Let $u_1, u_2, \dots$ be distributions on $\Omega$ such that for every $\varphi \in \mathcal{D}(\Omega)$ the sequence $(u_j(\varphi))$ converges in $\mathbb{K}$. Then

$$
u(\varphi) = \lim_{j \to \infty} u_j(\varphi) \qquad (\varphi \in \mathcal{D}(\Omega))
$$

defines a distribution $u$ on $\Omega$.

Moreover, $\mathcal{D}'(\Omega)$ is sequentially complete for the weak-star topology, which is the topology of pointwise convergence on $\mathcal{D}(\Omega)$, and also for the topology of uniform convergence on the bounded subsets of $\mathcal{D}(\Omega)$: every Cauchy sequence for one of these topologies converges for the same topology.

## Expansion

*The limit is a distribution.* The map $u$ is linear, as a pointwise limit of linear maps. Let $K \subseteq \Omega$ be compact and let $\mathcal{D}_K$ be the space of those $\varphi \in \mathcal{D}(\Omega)$ whose closed support lies in $K$. For $N \ge 0$ let $p_N(\varphi) = \sum_{|\alpha| \le N} \sup_{x \in \mathbb{R}^n} |\partial^\alpha \varphi(x)|$. By the continuity criterion for distributions it is enough to find $N$ and $C$ with $|u(\varphi)| \le C\, p_N(\varphi)$ for every $\varphi \in \mathcal{D}_K$.

The space $\mathcal{D}_K$, with the topology that the seminorms $p_0 \le p_1 \le \dots$ define, is the same space with the same topology when $K$ is regarded as a compact subset of $\mathbb{R}^n$ in place of $\Omega$. It is a Fréchet space, so some complete metric defines its topology. It is not empty, because it contains $0$. For an integer $m \ge 1$ put

$$
E_m = \{ \varphi \in \mathcal{D}_K : |u_j(\varphi)| \le m \ \text{for every } j \ge 1 \} .
$$

Each $E_m$ is closed in $\mathcal{D}_K$, because each $u_j$ is continuous on $\mathcal{D}_K$. A convergent sequence in $\mathbb{K}$ is bounded, so every $\varphi \in \mathcal{D}_K$ is in some $E_m$. If no $E_m$ had an interior point, the complements of the $E_m$ would be dense open sets with empty intersection, against the Baire category theorem. So there are $m \ge 1$, $\varphi_0 \in E_m$, $N \ge 0$ and $r > 0$ such that $\varphi_0 + \varphi \in E_m$ for all $\varphi \in \mathcal{D}_K$ with $p_N(\varphi) < r$. For these $\varphi$ and all $j$,

$$
|u_j(\varphi)| \le |u_j(\varphi_0 + \varphi)| + |u_j(\varphi_0)| \le 2m .
$$

Let $\varphi \in \mathcal{D}_K$ with $\varphi \ne 0$. Then $p_N(\varphi) \ge \sup |\varphi| > 0$, and the last inequality for $r \varphi / (2 p_N(\varphi))$ gives $|u_j(\varphi)| \le (4m/r)\, p_N(\varphi)$ for all $j$. For $\varphi = 0$ this is clear. With $j \to \infty$ we get $|u(\varphi)| \le (4m/r)\, p_N(\varphi)$ for every $\varphi \in \mathcal{D}_K$.

*The two topologies.* Let $(u_j)$ be a Cauchy sequence for the weak-star topology. Then $(u_j(\varphi))$ is a Cauchy sequence in $\mathbb{K}$ for every $\varphi \in \mathcal{D}(\Omega)$, so it converges, and by the first part the limit $u$ is a distribution. By its definition $u_j \to u$ for the weak-star topology.

Let $(u_j)$ be a Cauchy sequence for the topology of uniform convergence on bounded sets. Every set $\{\varphi\}$ is bounded, so $(u_j)$ is also a Cauchy sequence for the weak-star topology; let $u$ be its limit, a distribution. Let $B \subseteq \mathcal{D}(\Omega)$ be bounded and $\varepsilon > 0$. There is $J$ with $|u_j(\varphi) - u_k(\varphi)| \le \varepsilon$ for all $j, k \ge J$ and all $\varphi \in B$. With $k \to \infty$ we get $|u_j(\varphi) - u(\varphi)| \le \varepsilon$ for all $j \ge J$ and all $\varphi \in B$. So $u_j \to u$ uniformly on $B$.

This is the proof, and it is not part of the statement.

- Source-check: look in Hörmander's book for the theorem on pointwise limits of sequences of distributions, compare the statement with it and give the place.

## Depends on

- [Variable-order neighbourhoods in the space of test functions](variable-order-test-function-neighbourhoods.md): the LF topology.
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Continuity criterion for distributions by derivative bounds on compact sets](continuity-criterion-by-derivative-bounds-on-compact-sets.md)
- [Convergence of test functions](convergence-of-test-functions.md): each $\mathcal{D}_K$ is a Fréchet space, there with $\mathbb{R}^n$ in place of $\Omega$.
- [Baire category theorem for completely pseudometrizable spaces](../../../Topology/general-topology/baire-category-theorem.md)
- [Neighbourhoods through finitely many seminorms](../../../Topology/topological-modules/topologies-defined-by-seminorms/neighbourhoods-through-finitely-many-seminorms.md)

## Sources

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2) (not read; unverified).

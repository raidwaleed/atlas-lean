# Entropically regularized optimal transport problem

Let $X$ and $Y$ be measurable spaces equipped with probability measures $\mu \in \mathcal{P}(X)$ and $\nu \in \mathcal{P}(Y)$, let $c : X \times Y \to [0, \infty)$ be a cost function that is measurable for the product σ-algebra, and let $\varepsilon > 0$ be the entropic regularization parameter. The **entropically regularized optimal transport (EOT) cost** is

$$
\mathrm{OT}_\varepsilon(\mu, \nu) := \inf_{\pi \in \Pi(\mu, \nu)} \left\{ \int_{X \times Y} c(x, y)\, d\pi(x, y) + \varepsilon\, D(\pi \,\|\, \mu \otimes \nu) \right\} \in [0, \infty],
$$

where $\Pi(\mu, \nu)$ is the set of [couplings](../monge-kantorovich-existence-theorem/couplings.md) of $\mu$ and $\nu$, the integral is the [Kantorovich cost](../monge-kantorovich-existence-theorem/kantorovich-cost.md) of $\pi$, and $D(\pi \,\|\, \mu \otimes \nu)$ is the [relative entropy (Kullback–Leibler divergence)](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md), which may be $\infty$.

## Remarks

The source's claims beyond the statement above (not read; unverified). They are not part of the definition.

- **The regularization.** Entropic optimal transport augments the linear Kantorovich cost with a positive multiple of the relative entropy. This makes the optimization problem strictly convex and, on finite spaces, computationally tractable via Sinkhorn scaling; see [Linear convergence of the Sinkhorn–Knopp algorithm in Hilbert's projective metric](sinkhorn-knopp-hilbert-metric-linear-convergence.md).
- **Finite spaces.** On finite spaces, with all subsets measurable and with marginals $a \in \Delta_n$, $b \in \Delta_m$ and a cost matrix $C \in [0, \infty)^{n \times m}$, the cost is $\min_{P \in U(a, b)} \langle C, P \rangle + \varepsilon \sum_{i, j} P_{ij} \log \frac{P_{ij}}{a_i b_j}$, where $\Delta_n$ is the set of the probability vectors with $n$ entries, $U(a, b)$ is the set of the matrices with nonnegative entries, row sums $a$ and column sums $b$, and a term with $P_{ij} = 0$ is $0$. The same minimum is used for $C \in \mathbb{R}^{n \times m}$.

The following points follow from the definition and are not part of it.

- **Strict convexity.** On the convex set of the couplings for which the sum in the braces is finite, this sum is a strictly convex function of $\pi$.
- **Finiteness.** Because the product coupling $\mu \otimes \nu \in \Pi(\mu, \nu)$ satisfies $D(\mu \otimes \nu \,\|\, \mu \otimes \nu) = 0$, the infimum $\mathrm{OT}_\varepsilon(\mu, \nu)$ is finite whenever $c \in L^1(\mu \otimes \nu)$.
- **Real costs.** On finite spaces, adding a number $h$ to every entry of $C$ adds $h$ to the minimum above.

## Sources

- M. Cuturi, [*Sinkhorn distances: lightspeed computation of optimal transport*](https://proceedings.neurips.cc/paper/2013/hash/af21d0c97db2e27e13572cbf59eb343d-Abstract.html), Adv. Neural Inf. Process. Syst. 26 (2013), 2292–2300.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport: With Applications to Data Science*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019), 355–607: Section 4.1.

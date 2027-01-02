# Weighted geometric-mean bound on a flux with several substrates

Let a reaction have $p$ substrates, with a flux $v \ge 0$ and an individual flux $v_k \ge 0$ for each substrate $k$. For weights $\pi_1, \dots, \pi_p \ge 0$ with $\sum_k \pi_k \le 1$, the weighted geometric-mean bound on $v$ is $v \le \prod_k v_k^{\pi_k}$, where $0^0 = 1$.

**Theorem.** For such weights, the set

$$\Bigl\{(v, v_1, \dots, v_p) \in \mathbb R^{1+p} : v \ge 0,\ v_1, \dots, v_p \ge 0,\ v \le \prod_{k=1}^p v_k^{\pi_k}\Bigr\}$$

is convex.

See [Product bound on a flux with several substrates](product-bound-on-a-flux-with-several-substrates.md) and [Geometric-mean bound on a flux with two substrates](geometric-mean-bound-on-a-flux-with-two-substrates.md).

## Remarks

Suppose that each individual flux also satisfies a Michaelis–Menten bound $v_k \le V_kz_k/(K_k+z_k)$, with $V_k, K_k > 0$ and the concentration $z_k \ge 0$ of its substrate. Then, with these bounds and the concentrations as further variables, the set of the statement stays convex. This is derived here and is not part of the formal statement.

The source's claims beyond the statement above. For rational weights the bound is second-order cone representable (Equation 5).

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Equations (2)–(6), Sections 2–4, <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).

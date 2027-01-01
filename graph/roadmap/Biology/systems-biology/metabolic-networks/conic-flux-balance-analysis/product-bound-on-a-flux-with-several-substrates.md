# Product bound on a flux with several substrates

Let a reaction have $p \ge 2$ substrates, with a flux $v \ge 0$ and an individual flux $v_k \ge 0$ for each substrate $k$. The **product bound** on $v$ is $v \le v_1 v_2 \cdots v_p$.

**Theorem.** For $p \ge 2$, the set

$$\Bigl\{(v, v_1, \dots, v_p) \in \mathbb R^{1+p} : v \ge 0,\ v_1, \dots, v_p \ge 0,\ v \le \prod_{k=1}^p v_k\Bigr\}$$

is not convex.

See [Weighted geometric-mean bound on a flux with several substrates](weighted-geometric-mean-bound-on-a-flux-with-several-substrates.md).

## Proof sketch

The points $(0, 0, \dots, 0)$ and $(2^p, 2, \dots, 2)$ lie in the set. Their midpoint $(2^{p-1}, 1, \dots, 1)$ does not, since $2^{p-1} > 1$.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Equations (2)–(6), Sections 2–4, <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).

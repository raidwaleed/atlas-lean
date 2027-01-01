# Geometric-mean bound on a flux with two substrates

Let a reaction have two substrates, with a flux $v \ge 0$ and individual fluxes $v_1, v_2 \ge 0$ for the two substrates.

**Theorem.** For $v, v_1, v_2 \ge 0$, the geometric-mean bound $v \le v_1^{1/2} v_2^{1/2}$ is equivalent to the second-order cone constraint

$$\bigl\|(2v,\ v_1 - v_2)\bigr\|_2 \le v_1 + v_2,$$

where $\|\cdot\|_2$ is the Euclidean norm on $\mathbb R^2$.

See [Weighted geometric-mean bound on a flux with several substrates](weighted-geometric-mean-bound-on-a-flux-with-several-substrates.md).

## Proof sketch

Both conditions are equivalent to $v^2 \le v_1 v_2$, since $4v^2 + (v_1 - v_2)^2 \le (v_1 + v_2)^2$ is the same as $4v^2 \le 4v_1v_2$.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Equation (6), <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).

# Second-order cone representation of Michaelis–Menten flux bounds

Let $V > 0$ be the maximal rate and $K > 0$ the Michaelis constant of a reaction with Michaelis–Menten kinetics, $v$ its flux and $z$ the concentration of its substrate.

**Theorem.** For $V, K > 0$, $z \ge 0$ and $v \in \mathbb R$, the following are equivalent.

1. The flux bound $v \le Vz/(K+z)$.
2. The hyperbolic constraint $VK \le (V - v)(K + z)$ with $V - v \ge 0$.
3. The second-order cone constraint

    $$\left\| \begin{pmatrix} 2\sqrt{VK} \\ (V - v) - (K + z) \end{pmatrix} \right\|_2 \le (V - v) + (K + z),$$

    where $\|\cdot\|_2$ is the Euclidean norm on $\mathbb R^2$.

See [Michaelis–Menten rate law](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md), [Michaelis constant](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md) and [Feasible set of conic flux balance analysis](feasible-set-of-conic-flux-balance-analysis.md).

## Remarks

The source's claims beyond the statement above. The set of pairs $(v, z)$ with $v, z \ge 0$ that satisfy the flux bound is convex. This reflects that $z \mapsto Vz/(K+z)$ is concave on $z \ge 0$, so its hypograph is convex. The source writes the cone constraint in an equivalent rescaled form (Equation 4).

## Proof sketch

Expanding $(V - v)(K + z) \ge VK$ gives $Vz \ge v(K + z)$, the Michaelis–Menten inequality, and this inequality gives $v \le Vz/(K+z) < V$. The identity $x_1^2 \le x_2 x_3,\ x_2, x_3 \ge 0 \iff \|(2x_1, x_2 - x_3)\|_2 \le x_2 + x_3$ turns the hyperbolic constraint into a cone constraint.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Equations (2)–(6), Sections 2–4, <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).

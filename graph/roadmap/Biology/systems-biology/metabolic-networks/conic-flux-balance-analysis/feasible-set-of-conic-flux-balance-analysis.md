# Feasible set of conic flux balance analysis

**Setting.** Consider a metabolic network with $n$ reactions, $m$ metabolites and stoichiometric matrix $S \in \mathbb R^{m \times n}$. Let $v \in \mathbb R^n$ be the fluxes and $z \in \mathbb R^m$ the metabolite concentrations, with $\ell_j \le v_j \le u_j$ for every reaction $j$, and $z_k \ge 0$ and $a_k \le z_k \le b_k$ for every metabolite $k$, where the bounds $\ell, u \in \mathbb R^n$ and $a, b \in \mathbb R^m$ are given. Let every reaction $i$ have a substrate $\sigma(i)$, one of the metabolites, and let each reaction $i$ in a set $Q$ of reactions be limited by Michaelis–Menten kinetics in $\sigma(i)$, with maximal rate $V_i > 0$ and Michaelis constant $K_i > 0$:

$$0 \le v_i \le \frac{V_i\, z_{\sigma(i)}}{K_i + z_{\sigma(i)}}.$$

**Theorem.** The set of the pairs $(v, z)$ with $Sv = 0$ that satisfy all these bounds is convex.

See [Second-order cone representation of Michaelis–Menten flux bounds](second-order-cone-representation-of-michaelis-menten-flux-bounds.md) and [Product bound on a flux with several substrates](product-bound-on-a-flux-with-several-substrates.md).

## Remarks

The set stays convex, and its description by linear and second-order cone constraints remains, if some of the bounds $\ell_j$, $u_j$, $a_k$, $b_k$ are absent, if a substrate is given only for the reactions in $Q$, and with any finite number of further non-strict linear inequalities in $v$ and $z$. The condition $z_k \ge 0$ is kept. This is derived here and is not part of the formal statement.

The source's claims beyond the statement above. **Conic flux balance analysis** (CFBA) maximizes a linear objective $c^\top v$ over this set. This is a second-order cone program.

This formulation treats the steady-state fluxes and concentrations as joint variables. Linear flux balance analysis cannot predict concentrations, since fluxes are its only variables; CFBA keeps the problem tractable while coupling fluxes to concentrations. Taylor, Rapaport and Dochain (§§2–4) use conic duality to study how the optimal value varies with the maximal rates $V_i$ and Michaelis constants $K_i$. They also discuss dynamic flux balance and minimal cuts involving reactions and metabolites, and relate these cuts to irreducible infeasible subsystems of the conic constraints, which they study through extreme points of an alternative system. This is not part of the formal statement.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Equations (2)–(6), Sections 2–4, <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).

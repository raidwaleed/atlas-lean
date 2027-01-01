# Negative-cycle optimality criterion for minimum-cost flows

A feasible flow in a finite directed network with prescribed vertex supplies and capacity bounds has minimum total cost if and only if its residual network contains no directed cycle of negative cost, equivalently if and only if there exist vertex potentials making every residual reduced cost nonnegative.

Let $D = (V, A)$ be a finite directed graph, in which parallel arcs and loops are allowed, with real lower and upper arc capacities $l \le u$ ($l, u : A \to \mathbb{R}$), real arc costs $c : A \to \mathbb{R}$, and vertex supplies $b : V \to \mathbb{R}$ with $\sum_{v \in V} b(v) = 0$. Let $f : A \to \mathbb{R}$ be a feasible flow ($l \le f \le u$ and $f(\delta^{\mathrm{out}}(v)) - f(\delta^{\mathrm{in}}(v)) = b(v)$ for all $v \in V$), and let $N_f$ be its [residual network](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-cost-flows-and-residual-potentials/residual-arc.md): each arc $a = (x, y)$ gives a forward arc from $x$ to $y$ of cost $c(a)$ when $f(a) < u(a)$, and a reverse arc $a^{-1}$ from $y$ to $x$ of cost $-c(a)$ when $f(a) > l(a)$. A [directed cycle](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-cost-flows-and-residual-potentials/is-elementary-cycle.md) is a nonempty closed directed walk that visits no vertex twice, apart from ending where it starts; a loop is a cycle with one arc. Then the following three conditions are equivalent:

1. $f$ minimizes $\sum_{a \in A} c(a) g(a)$ over all feasible flows $g$ with supplies $b$ and bounds $l \le g \le u$.
2. $N_f$ contains no directed cycle of strictly negative total cost.
3. There exists a vertex potential $\pi : V \to \mathbb{R}$ such that every arc $e$ of $N_f$, from $x$ to $y$ and with residual cost $c_f(e)$, satisfies the [reduced-cost condition](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-cost-flows-and-residual-potentials/is-residual-potential.md)

$$
c_f(e) + \pi(x) - \pi(y) \ge 0.
$$

## Proof sketch

For (1) $\Rightarrow$ (2), suppose that $N_f$ has a directed cycle $C$ of negative cost. It does not contain both an arc and its reverse: otherwise it would consist of these two arcs and have cost $0$. Let $\varepsilon > 0$ be the least residual capacity on $C$, where a forward arc $a$ has residual capacity $u(a) - f(a)$ and a reverse arc $a^{-1}$ has residual capacity $f(a) - l(a)$. Pushing $\varepsilon$ units around $C$ produces a feasible flow $g$ with $\sum_{a} c(a) g(a) = \sum_{a} c(a) f(a) + \varepsilon\, c_f(C) < \sum_{a} c(a) f(a)$, where $c_f(C)$ is the cost of $C$, so $f$ does not have minimum cost. The implications (2) $\Rightarrow$ (3) and (3) $\Rightarrow$ (1) are the [reduced-cost optimality certificate for minimum-cost flow](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/potential-certificate-for-minimum-cost-flow.md).

## Sources

- M. Klein, "A primal method for minimal cost flows with applications to the assignment and transportation problems", *Management Science* 14(3) (1967), 205–220, <https://doi.org/10.1287/mnsc.14.3.205>
- R. K. Ahuja, T. L. Magnanti, and J. B. Orlin, *Network Flows: Theory, Algorithms, and Applications*, Prentice Hall, 1993, §9.3, Theorems 9.1 and 9.3.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §12.2, Theorem 12.1, <https://link.springer.com/book/9783540443896>

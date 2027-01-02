# Megiddo's linear-time linear programming in fixed dimension

In every fixed dimension, a linear program with n constraints can be solved deterministically with a number of arithmetic operations linear in n, by prune-and-search that discards a constant fraction of the constraints in each round.

**Theorem (Megiddo, 1984).** For every $d \ge 1$ there are a constant $C(d)$ and a deterministic algorithm that, given $c \in \mathbb{R}^d$ and $n \ge 0$ constraints $a_i^{\top} x \ge b_i$ ($a_i \in \mathbb{R}^d$, $b_i \in \mathbb{R}$), uses at most $C(d)\,(n + 1)$ arithmetic operations and comparisons on real numbers and reports exactly one of three outcomes for $\min\{c^{\top}x : a_i^{\top}x \ge b_i,\ 1 \le i \le n\}$: (a) the feasible set is nonempty and $c^{\top}x$ is bounded below on it, together with a minimizing point; (b) the feasible set is nonempty and $c^{\top}x$ is unbounded below on it; (c) the feasible set is empty, together with a point minimizing $f(x) = \max_i (b_i - a_i^{\top}x)$ (a minimum exists, and its value is positive). Megiddo's recurrence gives $C(d) = 2^{O(2^d)}$.

For $n = 0$ the feasible set is $\mathbb{R}^d$, so the outcome is (a), with any point, if $c = 0$ and (b) otherwise. The certificate in case (c) is what the recursion on the dimension needs.

## Expansion

*Oracle.* Given a hyperplane $\{\alpha^{\top}x = \gamma\}$, eliminate one variable and solve the $(d-1)$-dimensional problem on it recursively. If that problem is unbounded, or yields an optimal point (respectively a minimizer of $f$) at which local tests on the constraints tight there show global optimality, the final outcome lies on the hyperplane; otherwise these tests, which solve at most two further small $(d-1)$-dimensional problems, show on which side all optimal points (respectively all minimizers of $f$) lie, convexity of these sets making the answer well defined.

*Prune and search.* Pair up constraints and, for each pair, consider the hyperplane where the two constraints are equal: on the side of it that contains the optimum one of the two constraints implies the other, so once this side is known the weaker constraint can be dropped there (pairs with equal left-hand sides are compared directly). Megiddo's multidimensional search, using linear-time median selection, decides the side for a fixed fraction $2^{1-2^d}$ of these hyperplanes with at most $2^{d-1}$ oracle calls: it pairs hyperplanes with slopes of opposite sign and searches twice in dimension $d - 1$, so its fraction and its number of calls satisfy $\beta(1) = \frac12$, $\beta(d) = \beta(d-1)^2/2$ and $\alpha(1) = 1$, $\alpha(d) = 2\alpha(d-1)$. Each oracle call solves at most three problems in dimension $d - 1$, and one constraint is dropped for each decided pair, which leaves at most $n(1 - 2^{-2^d}) + O(1)$ constraints. So $LP(n, d) \le 3 \cdot 2^{d-1} LP(n, d-1) + LP(n(1 - 2^{-2^d}) + O(1), d) + O(nd)$; induction on $d$ gives $LP(n, d) \le C(d)\, n$ with $C(d) = 2^{O(2^d)}$ (Section 5).

Key unstated prerequisites needed before this node is ready for formalization:

- Linear-time median selection
- The $(d-1)$-dimensional oracle deciding the side of a hyperplane containing all optimal points or all minimizers of $f$
- Implication between the two constraints of a pair on each side of their equality hyperplane, which makes one of them redundant on the side known to contain the optimum
- Solution of the two-parameter recurrence by induction on the dimension

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Megiddo, "Linear programming in linear time when the dimension is fixed", *Journal of the ACM* 31(1) (1984), 114–127, [https://doi.org/10.1145/2422.322418](https://doi.org/10.1145/2422.322418) (main theorem; the oracle in Section 4 and the bound on C(d) in Section 5).

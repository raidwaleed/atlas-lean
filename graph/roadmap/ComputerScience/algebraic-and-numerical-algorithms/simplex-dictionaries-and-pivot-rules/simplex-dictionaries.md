# Simplex dictionaries and pivoting

Let the variables $x_i$ be indexed by a finite linearly ordered set. Over a field $K$, a **dictionary** consists of a set $B$ of basic indices, one equation $x_i = \beta_i + \sum_{j \notin B} a_{ij} x_j$ for each $i \in B$, and an objective $z = z_0 + \sum_{j \notin B} c_j x_j$. Its **solutions** are the assignments satisfying all equations. The **basic solution** sets all nonbasic variables to zero.

A **pivot** with entering index $s \notin B$ and leaving index $r \in B$ requires $a_{rs} \ne 0$. Solve row $r$ for $x_s$, substitute the resulting expression into the other equations and the objective, and replace $r$ by $s$ in $B$. This preserves the solution set and the objective value at each solution.

For the following claims let $K$ be a linearly ordered field. Maximize $z$ over **feasible solutions**, those with $x_i \ge 0$ for every variable (basic or nonbasic). A dictionary is **feasible** if its basic solution is feasible, that is, if $\beta_i \ge 0$ for all $i \in B$.

For a feasible dictionary:

- If $c_j \le 0$ for all nonbasic $j$, the basic solution is optimal.
- If $c_s > 0$ for a nonbasic $s$ and $a_{is} \ge 0$ for all $i \in B$, the objective is unbounded above along the feasible ray obtained by increasing $x_s$ from zero with all other nonbasic variables zero.
- If $c_s > 0$ for a nonbasic $s$ and some $a_{is} < 0$, the **ratio test** chooses a leaving index $r$ minimizing $\beta_i/(-a_{is})$ over $i\in B$ with $a_{is}<0$. Any minimizer gives a feasible dictionary after the pivot, with new objective constant $z_0 + c_s\beta_r/(-a_{rs}) \ge z_0$. The step can be zero. The same pivot rule for any nonbasic $s$ with some $a_{is}<0$ also gives a feasible dictionary, with objective constant $z_0+c_s t$ for the minimum ratio $t\ge0$; so the constant does not decrease if $c_s\ge0$.

## Sources

- V. Chvátal, "Linear Programming", W. H. Freeman, 1983.

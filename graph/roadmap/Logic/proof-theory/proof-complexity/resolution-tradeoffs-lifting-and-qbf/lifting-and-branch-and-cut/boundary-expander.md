# Boundary expansion of a system of equations

Let $J$ and $I$ be sets, and let $A_j$ be a finite subset of $I$ for each $j \in J$, for example the set of the variables that occur in the $j$-th equation of a system. For a finite set $W \subseteq J$, the *boundary* $\partial W$ is the set of the $i$ that lie in $A_j$ for exactly one $j \in W$.

Let $r \ge 0$ be an integer and let $c$ be a real number. The family $(A_j)_{j \in J}$ is an **$(r, c)$-boundary expander** if

$$
|\partial W| \ge c\, |W| \qquad \text{for every finite } W \subseteq J \text{ with } |W| \le r.
$$

A system of equations has a constraint-variable graph, the bipartite graph with an edge between an equation and each variable that occurs in it. In this graph $A_j$ is the set of neighbours of the $j$-th equation.

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.2, Definition 5.7 of boundary expanders).

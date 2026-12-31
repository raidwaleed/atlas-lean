# The unequal-length predicate on two selector lists

Fix distinct stack variables $x,y,x_0,x_1$ in a selector graph with labeling $\ell$. For a bit $a$, the atom $u\mapsto_a r$ requires exactly one cell, at $\ell(u)$ with selector tuple $(\ell(x_a),\ell(r))$. A binary list of length $n\ge 0$ from $x$ consists of nodes $p_0,\ldots,p_n$ with $p_0=\ell(x)$ and distinct cell addresses $p_0,\ldots,p_{n-1}$. The tuple at $p_i$ for $i<n$ is $(\ell(x_a),p_{i+1})$ for some bit $a$ depending on $i$. The terminal pointer $p_n$ is unrestricted. Lists from $y$ are defined in the same way. Two lists partition the cells if their sets of cell addresses are disjoint and together cover all allocated nodes; either set may be empty.

Use finite complete unfoldings of the predicates below. The bar separates alternative clauses, $*$ partitions the cells without changing selectors or labels, and the next pointers $r,s$ that occur in a clause are existentially quantified. Include the indicated clauses for all bits $a,b$.

$$
\begin{aligned}
L(u) &:= u\mapsto_a r \mid u\mapsto_a r * L(r),\\
U(u,v) &:= L(u) \mid L(v) \mid u\mapsto_a r * v\mapsto_b s * U(r,s).
\end{aligned}
$$

**Characterization.** For integers $k\ge 0$ and $d\ge 1$, $U(x,y)$ has a satisfying unfolding with $k$ recursive steps of $U$ followed by $d$ uses of clauses of $L$ if and only if two lists from $x$ and $y$ partition the allocated cells and have lengths $k$ and $k+d$ in either order. The shorter list may be empty.

In particular, if two given lists from $x$ and $y$ partition the cells and both terminal pointers are unallocated, $U(x,y)$ holds exactly when those lists have unequal lengths. With arbitrary terminal pointers the characterization concerns existence of a partition, not the lengths in a specified partition.

## Depends on

None.

## Proof depends on

- [Unfoldings of the two-list tiling predicate](pcp-tiling-predicate-unfoldings.md)

## Expansion

A remaining prerequisite is the characterization of the heaps satisfying $L$ as exactly the nonempty binary lists occupying the entire heap, with no freshness requirement on their terminal pointer.

## Sources

The characterization is derived here. For the selector-graph conventions, the [two-list reduction](pcp-two-list-reduction.md) records this credit:

- Timos Antonopoulos, Nikos Gorogiannis, Christoph Haase, Max Kanovich and Joël Ouaknine, "Foundations for decision problems in separation logic with general inductive predicates", *Foundations of Software Science and Computation Structures (FoSSaCS 2014)*, Lecture Notes in Computer Science 8412, Springer, 411–425, 2014, <https://doi.org/10.1007/978-3-642-54830-7_27>; read as the open-access publisher version: Section 2 (syntax and selector-graph semantics), Theorem 3 and its proof in Section 3, and Remark 4.

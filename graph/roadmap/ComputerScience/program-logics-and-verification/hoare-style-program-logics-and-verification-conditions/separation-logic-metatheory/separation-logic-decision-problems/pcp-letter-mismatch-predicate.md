# The letter-mismatch predicate on two selector lists

In a selector graph let $x,y,x_0,x_1$ be distinct stack variables with labels $\ell$, where $\ell(x_0)\ne\ell(x_1)$. Write $u\mapsto_a r$ for a single cell at $\ell(u)$ with exactly the selectors $(\ell(x_a),\ell(r))$. A list from a variable starts at its label. Its cells have distinct addresses and selector tuples of the form $(\ell(x_a),q)$: the bit read is $a$ and the next node is $q$. Disjointness refers only to the cell addresses. Terminal pointers may be shared or allocated; an empty list ends at its starting node.

The predicate $M(u,v)$ has the following alternatives, one for each pair of bits $a,b$. Both $r$ and $s$ are existentially bound in each clause.

$$
\begin{array}{ll}
u\mapsto_a r * v\mapsto_b s * M(r,s) & (a=b),\\
u\mapsto_a r * v\mapsto_b s * \mathsf{tt} & (a\ne b).
\end{array}
$$

Here $*$ splits the cells disjointly, preserving selectors and labels, and $\mathsf{tt}$ accepts any heap. Satisfaction requires a finite complete unfolding.

**Characterization.** For every integer $k\ge 0$, $M(x,y)$ has a satisfying unfolding with $k$ recursive steps if and only if the heap contains two disjoint lists from $x$ and $y$, each of length $k+1$, whose first $k$ bits agree and whose last bits differ. Cells outside the two lists are unrestricted.

If the heap is exhausted by two given disjoint lists from $x$ and $y$ with unallocated terminal pointers, $M(x,y)$ holds exactly when their words differ at some position present in both. In particular, a strict prefix alone is not a letter mismatch.

## Depends on

None.

## Proof depends on

- [Unfoldings of the two-list tiling predicate](pcp-tiling-predicate-unfoldings.md)

## Expansion

A remaining prerequisite is uniqueness of the word and endpoint read along a selector list of prescribed length from a given node when the two bit labels are distinct.

## Sources

The characterization is derived here. For the selector-graph conventions, the [two-list reduction](pcp-two-list-reduction.md) records this credit:

- Timos Antonopoulos, Nikos Gorogiannis, Christoph Haase, Max Kanovich and Joël Ouaknine, "Foundations for decision problems in separation logic with general inductive predicates", *Foundations of Software Science and Computation Structures (FoSSaCS 2014)*, Lecture Notes in Computer Science 8412, Springer, 411–425, 2014, <https://doi.org/10.1007/978-3-642-54830-7_27>; read as the open-access publisher version: Section 2 (syntax and selector-graph semantics), Theorem 3 and its proof in Section 3, and Remark 4.

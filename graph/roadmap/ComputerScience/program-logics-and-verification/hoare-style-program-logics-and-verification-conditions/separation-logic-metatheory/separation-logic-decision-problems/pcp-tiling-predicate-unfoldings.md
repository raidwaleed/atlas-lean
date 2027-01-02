# Unfoldings of the two-list tiling predicate

Let $P$ be a finite list of pairs of binary words. Fix distinct stack variables $x,y,x_0,x_1$ with labels $\ell$ in a selector graph. Write $u\mapsto_a r$ for the atom owning just the cell at $\ell(u)$, with selector tuple $(\ell(x_a),\ell(r))$, where $a\in\{0,1\}$. Separating conjunction $*$ partitions the allocated cells, retaining their selectors and the labels. Calls are interpreted by finite complete unfoldings.

For $w=a_1\cdots a_n$, write $C_w(u;u')$ for the separating conjunction of the atoms $u_{i-1}\mapsto_{a_i}u_i$ for $1\le i\le n$, with $u_0=u$ and $u'=u_n$. The variables $u_1,\ldots,u_n$ are fresh and existentially bound over the whole clause. For the empty word this notation contributes $\mathsf{emp}$ (no cells) and uses $u$ itself for $u'$.

Give $T(u,v)$ a finite nonempty family of exit clauses that do not call $T$, even indirectly, and one further clause per $(w,z)\in P$:

$$
C_w(u;u') * C_z(v;v') * T(u',v').
$$

**Characterization.** For every $k\ge 0$ and sequence of $k$ tiles from $P$ (repetitions allowed), $T(x,y)$ admits a satisfying unfolding with exactly these tile choices in order and then an exit if and only if the allocated cells split into:

- two lists spelling the top and bottom words of the sequence from $\ell(x)$ and $\ell(y)$, respectively;
- a remainder satisfying an exit clause with the two terminal pointers as arguments.

A list for $a_1\cdots a_n$ has nodes $p_0,\ldots,p_n$ starting at the given node, with selector tuple $(\ell(x_{a_i}),p_i)$ at $p_{i-1}$. All source addresses across the two lists are distinct. Terminal pointers need not be fresh; an empty list ends at its start.

In particular, with $\mathsf{emp}$ as the sole exit, the models are exactly the heaps exhausted by the two lists of some finite tiling. This includes the empty tiling even for $P$ empty. A tile may have either or both words empty.

## Depends on

- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Top word of a sequence of dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/top.md)
- [Bottom word of a domino sequence](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/bottom.md)

## Proof depends on

None.

## Expansion

A remaining prerequisite is the decomposition of a selector list at a given word cut, including cuts at either end and lists whose terminal pointer is allocated.

## Sources

The characterization with arbitrary exits is derived here. For the selector-graph conventions, the [two-list reduction](pcp-two-list-reduction.md) records this credit:

- Timos Antonopoulos, Nikos Gorogiannis, Christoph Haase, Max Kanovich and Joël Ouaknine, "Foundations for decision problems in separation logic with general inductive predicates", *Foundations of Software Science and Computation Structures (FoSSaCS 2014)*, Lecture Notes in Computer Science 8412, Springer, 411–425, 2014, <https://doi.org/10.1007/978-3-642-54830-7_27>; read as the open-access publisher version: Section 2 (syntax and selector-graph semantics), Theorem 3 and its proof in Section 3, and Remark 4.

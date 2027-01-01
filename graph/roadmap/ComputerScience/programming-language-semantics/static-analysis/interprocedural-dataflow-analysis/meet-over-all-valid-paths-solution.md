# Meet-over-all-valid-paths solution of an IFDS problem

Let $(G^*, D, F, M, \sqcap)$ be an [IFDS problem](ifds-problems-and-the-meet-over-all-valid-paths.md). The *path function* of a path $q$ in $G^*$ with edges $e_1, \dots, e_j$, in the order in which they are traversed, is

$$\mathrm{pf}_q = M(e_j) \circ \dots \circ M(e_1) : 2^D \to 2^D,$$

and the path function of an empty path is the identity. Let $\top = \emptyset$ when the meet $\sqcap$ is union, and $\top = D$ when it is intersection.

Let $s_{\mathrm{main}}$ be the start node of the main procedure, and let $\mathrm{IVP}(s_{\mathrm{main}}, n)$ be the set of [valid paths](valid-paths-and-ivp.md) from $s_{\mathrm{main}}$ to a node $n$. The *meet-over-all-valid-paths solution* assigns to each node $n$ of $G^*$ the set

$$\mathrm{MVP}_n = \bigsqcap_{q \in \mathrm{IVP}(s_{\mathrm{main}}, n)} \mathrm{pf}_q(\top) \subseteq D,$$

the union or the intersection of the sets $\mathrm{pf}_q(\top)$, according to the meet. If there is no valid path from $s_{\mathrm{main}}$ to $n$, then $\mathrm{MVP}_n = \top$.

## Remarks

See [Complementary union problem of an intersection IFDS problem](complementary-union-problem.md) for the relation between the solutions for the two meets.

The source's claims beyond the statement above. Restricting the meet to valid paths, instead of all paths of the supergraph, rules out paths that return to a call site other than the one they called from.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 2, Definition 2.5 (path functions) and Definition 2.6 (the meet-over-all-valid-paths solution).

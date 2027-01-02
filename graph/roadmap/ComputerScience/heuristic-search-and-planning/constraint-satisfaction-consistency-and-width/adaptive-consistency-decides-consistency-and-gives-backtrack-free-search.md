# Adaptive consistency decides consistency and gives backtrack-free search

Let a [constraint network](constraint-networks-and-their-primal-graphs.md) have variables $X_1, \dots, X_n$ and constraints given as relations, and fix an ordering $d = X_1, \dots, X_n$ with [induced width](../../machine-learning/probabilistic-graphical-models/induced-width-of-an-ordering.md) $w^*(d)$ of its primal graph. The *join* $R_S \bowtie R_{S'}$ of two relations is the set of assignments to $S \cup S'$ whose restrictions to $S$ and to $S'$ lie in $R_S$ and $R_{S'}$. The *projection* $\pi_A(R_S)$ onto $A \subseteq S$ restricts every tuple to $A$.

**Adaptive consistency** tests nullary constraints first: reject an empty relation and discard $\{()\}$. Skip empty buckets; a missing prior relation means the full table. Place each remaining constraint in the bucket of the latest variable of its scope. It then processes $p = n, n - 1, \dots, 1$: if the relations in the bucket of $X_p$ are $R_{S_1}, \dots, R_{S_m}$, it forms $A = \bigcup_j S_j \setminus \{X_p\}$ and $R_A \leftarrow R_A \cap \pi_A(R_{S_1} \bowtie \dots \bowtie R_{S_m})$, where $R_A$ on the right is a relation on $A$ already present, if any. If $R_A$ is empty, it reports the network inconsistent; otherwise, if $A$ is nonempty, it adds $R_A$ to the bucket of the latest variable of $A$. When $A$ is empty, $R_A$ is a relation on the empty scope, either $\{()\}$ or $\emptyset$, and serves only as this test. Then:

1. **It decides consistency:** the network has a solution if and only if the initial nullary tests pass and no relation $R_A$ produced is empty.
2. **It makes the network backtrack-free:** if the network is consistent, then the union of the buckets is an equivalent set of constraints along $d$, and assigning $X_1, \dots, X_n$ in this order, each a value consistent with the earlier values and satisfying all the constraints in its bucket, always succeeds without backtracking.
3. **Complexity:** for $m$ input tables and maximum domain size $k$, the algorithm performs $O\bigl((m+n)\,k^{w^*(d)+1}\bigr)$ tuple operations. The joint scope at each step consists of the current variable and at most $w^*(d)$ earlier neighbours. Keeping all buckets for the search in item 2, it needs $O\bigl((m+n)\,k^{w^*(d)+1}\bigr)$ table entries, including the input tables and the temporary joins.

**Bounded induced width.** If $k$ is bounded and $m = O(n)$, the number of tuple operations and the number of table entries are both at most linear in $n$ times an exponential in $w^*(d)$. If the domains and relations are listed explicitly, then for every fixed bound on $w^*(d)$ the algorithm decides consistency in polynomial time, and if the network is consistent, the search finds a solution in polynomial time.

The ordering need not be given. For a fixed $b$, if some ordering has induced width at most $b$, the primal graph has treewidth at most $b$, and a tree decomposition of width at most $b$ can be [found in linear time](../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/bodlaender-linear-time-treewidth.md). It gives an ordering of induced width at most $b$: drop each leaf bag that is contained in its neighbour, take a variable that occurs only in the bag of a leaf as the last of the remaining variables, remove it, and repeat. These bounds, with their dependence on $m$ and $k$, are derived here.

## Depends on

- [Constraint networks and their primal graphs](constraint-networks-and-their-primal-graphs.md)
- [Induced width of an ordering](../../machine-learning/probabilistic-graphical-models/induced-width-of-an-ordering.md)

## Proof depends on

- [Bodlaender's linear-time FPT algorithm for treewidth](../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/bodlaender-linear-time-treewidth.md), for an ordering that is not given
- [Bucket elimination over a commutative semiring](../../machine-learning/probabilistic-graphical-models/bucket-elimination-over-a-commutative-semiring.md)

## Sources

- R. Dechter, "Bucket elimination: a unifying framework for reasoning", *Artificial Intelligence* 113 (1999) 41–85, doi:[10.1016/S0004-3702(99)00059-4](https://doi.org/10.1016/S0004-3702(99)00059-4), author copy <http://ics.uci.edu/~dechter/publications/r76A.pdf>, §2, Fig. 3, Theorems 1–2, pp. 45–48.

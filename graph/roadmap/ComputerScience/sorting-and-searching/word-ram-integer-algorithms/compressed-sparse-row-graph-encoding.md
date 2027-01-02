# Compressed-sparse-row encoding of a directed graph

Let the vertices of a directed multigraph be the integers $u$ with $0 \le u < n$, where $n$ is a natural number, possibly zero. For each $u$, let $G_u$ be the ordered list of its outgoing arcs. Each entry is a pair $(t,c)$ consisting of a target vertex $t$ and a natural weight $c$, which may be zero. Keep repeated entries as separate arcs. For an unweighted graph, use weight $1$ for every arc.

Concatenate the lists in increasing order of $u$, writing $(t_j,c_j)$ for entry $j$ and $m$ for the number of entries. The offset $b_i$ counts the entries in the rows before $i$:

$$
b_i = \sum_{0 \le u < i} |G_u| \qquad (0 \le i \le n).
$$

Thus $0=b_0 \le \cdots \le b_n=m$, and row $u$ occupies the arc indices $b_u \le j < b_{u+1}$, starting the numbering at zero.

The **compressed-sparse-row (CSR) encoding** is the sequence of natural numbers obtained by writing $n$, then $b_0,\ldots,b_n$, then the two words $t_j,c_j$ in that order for each $j=0,\ldots,m-1$. The last part is empty when $m=0$.

See the [word count](compressed-sparse-row-word-count.md) and the [scan of one row](compressed-sparse-row-scan.md) on the [word RAM](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md).

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press, 2009 (not read; unverified).
- R. E. Tarjan, *Data Structures and Network Algorithms*, SIAM, 1983 (not read; unverified).

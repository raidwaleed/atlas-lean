# The k-shrink problem and the reasonable removing space

Let $t$ be a finite unrooted tree with leaf set $\mathcal{L}$, $|\mathcal{L}| = n$, and nonnegative branch lengths, and let $\delta(a,b)$ be the path length between leaves $a,b$. For $A \subseteq \mathcal{L}$ write $t|_A$ for the restriction of $t$ to $A$ and $t \setminus a = t|_{\mathcal{L}\setminus\{a\}}$. The **diameter** of $t$ is $\max_{a,b}\delta(a,b)$, and $0$ if $t$ has no leaf; an unordered pair of two distinct leaves attaining it is a **diameter pair**, $P(t)$ is the set of diameter pairs, and $D(t) = \{a : \exists x,\ \{a,x\} \in P(t)\}$ is the **diameter set**.

**The k-shrink problem.** Given $t$ and $1 \le k \le n$, find for every $1 \le i \le k$ a set $R^*_i(t) \subseteq \mathcal{L}$ of $i$ leaves whose removal minimizes the diameter of $t|_{\mathcal{L}\setminus R^*_i(t)}$.

A removal of leaf $a$ is **reasonable** if $a \in D(t)$; an $i$-set of leaves is a **reasonable $i$-removing set** if some ordering of it is a chain of reasonable removals, and the set of these is the **$i$-removing space** $S_i(t)$. The tree is **singly paired** if $|P(t|_A)| = 1$ for every $A \subseteq \mathcal{L}$ with at least two leaves.

1. (Persistence of diameter leaves.) If $n \ge 3$ and $a \in D(t)$, then $D(t)\setminus\{a\} \subseteq D(t\setminus a)$.
2. (Optimality of the reasonable space.) If $t$ is singly paired, then for $1 \le k < n$ every optimal removing set lies in the reasonable space: $R^*_k(t) \in S_k(t)$.
3. (Linear width.) If $t$ is singly paired, then $|S_k(t)| = k+1$ for $0 \le k < n$, so the reasonable search DAG up to level $k$, whose nodes are the sets in $S_0(t), \dots, S_k(t)$, has $(k+1)(k+2)/2$ nodes.
4. (Arbitrary tie-breaking.) For any tree $t$, any $1 \le k < n$, and any diameter pair $\{a,b\} \in P(t)$, the subset of $S_k(t)$ whose members contain $a$ or $b$ (a pair-restricted removing space) contains at least one optimal $k$-removing set.

## Depends on

- [Tree metrics](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-tree-metric.md)

## Remarks

Common children with ties (not part of the formal statement). Even with tied diameter pairs, any two distinct nodes at level $i<n-1$ of the reasonable search DAG with a common parent have a common child: remove both chosen leaves from the parent. This is possible by item 1, since at least three leaves remain at the parent.

The source's claims beyond the statement above. Let $t$ have no vertex of degree $2$. Mai and Mirarab (2018, Methods) give the running time $O(k^2 h + n)$ for their algorithm, where $h$ is the height of a rooted copy of $t$: after a linear-time preprocessing that stores, at every node of an arbitrarily rooted copy of $t$, the farthest descendant leaf and, where the node has at least two child branches, the best two-branch distance, it computes optimal sets $R^*_1(t),\dots,R^*_k(t)$ for $1 \le k < n$.

Convention note (not part of the formal statement; no claim about the source's convention). If a leaf may form a diameter pair with itself, item 1 also holds for $n<3$ and items 2 and 4 also hold for $1 \le k=n$: a single leaf then is in a diameter pair, so the last leaves can go by reasonable removals too.

Running time (derived here from the bound above; not part of the formal statement and not attributed to the source). For a tree with $O(n)$ vertices the same bound follows by first suppressing degree-two vertices in linear time, adding lengths along each suppressed path to preserve leaf distances; for $k=n$, solve for $1\le i<n$ and append $R_n^*(t)=\mathcal L$ in $O(n)$ extra time without a final reasonable removal.

## Expansion

Only removing a diameter leaf can shrink the diameter, and removing one end of a diameter pair leaves the other end on-diameter if at least two leaves remain (item 1). For a singly paired tree, two nodes of a row $i < n-1$ with a common parent have a common child in the next row, and row $i < n$ has $i+1$ nodes (item 3). Greedy removal need not be optimal, but for $1 \le k < n$ searching this DAG finds an optimal $k$-removing set. When all branch lengths are positive and diameter pairs are tied, the tree has a unique midpoint that partitions $D(t)$ into diameter groups; the diameter can only decrease once all but one group is removed. For each group to be kept, one end of any given diameter pair lies outside it, so its removal can be the first of a chain of reasonable removals that removes the other groups. This is why ties may be broken arbitrarily (item 4). The source then screens the proportional reductions of the least diameter from one removal count to the next, as long as that diameter is positive, with a tail test at level $\alpha$, per tree, pooled over gene trees, or per species, to flag outlier long branches.

## Sources

- U. Mai and S. Mirarab, "TreeShrink: fast and accurate detection of outlier long branches in collections of phylogenetic trees", BMC Genomics 19 (Suppl 5) (2018), 272, Methods, Proposition 1, Theorems 1–3, Corollaries 1–2 and Proposition 2, <https://doi.org/10.1186/s12864-018-4620-2>, PMCID: PMC5998883.

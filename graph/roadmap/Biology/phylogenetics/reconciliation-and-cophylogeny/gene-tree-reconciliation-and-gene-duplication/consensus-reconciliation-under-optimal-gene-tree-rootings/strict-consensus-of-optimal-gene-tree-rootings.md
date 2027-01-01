# Strict consensus of optimal gene tree rootings

Let $G_U$ be a finite [unrooted binary tree](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) with $n$ labelled leaves; then $n\ge2$. Placing a root on an edge $e$ of $G_U$ gives a rooted binary tree $G_e$ on the same leaves. A *cluster* of a rooted tree is the set of leaves below one of its nodes, and a rooted tree is given by its clusters. An *internal node* is a node whose cluster has at least two leaves, so the root counts as one. The *strict consensus* of a nonempty set of rooted trees on the same leaves is the rooted tree whose clusters are the clusters common to all of them.

**Theorem.**

1. Different edges $e$ give different rooted trees $G_e$.
2. Let each edge $e$ have a cost $\mathrm{cost}(e)$ in a totally ordered set. Let $R$ be the set of the edges of least cost, let $k$ be the number of its elements, and let $SC$ be the strict consensus of the trees $G_e$ with $e\in R$. Then $R$ is not empty, and:
   - every internal node of $SC$ other than its root has exactly two children, and the clusters of $SC$ contained in its cluster are the same as those of $G_e$, for every $e\in R$;
   - $SC$ has at most $(n-1)-\lfloor k/2\rfloor$ internal nodes.
3. For every integer $k$ with $1\le k\le|E(G_U)|$ there is a set of $k$ edges of $G_U$ for which the strict consensus of the trees $G_e$ has exactly $(n-1)-\lfloor k/2\rfloor$ internal nodes.

See [Consensus reconciliation of an unrooted gene tree](consensus-reconciliation-of-optimal-rootings.md) for the use of $SC$ in reconciliation.

## Remarks

- The main example is a gene tree $G_U$ with a rooted species tree and fixed costs for duplications, transfers and losses, where $\mathrm{cost}(e)$ is the least cost of a reconciliation of $G_e$ with the species tree. Then $R$ is the set of optimal rootings.
- By item 2, below a node of $SC$ other than the root all optimal rootings have the same subtree. The [consensus reconciliation](consensus-reconciliation-of-optimal-rootings.md) summarizes the reconciliations of the optimal rootings on these conserved subtrees.
- Optimal rootings are called *maximally clustered* when the bound in item 2 is attained. Item 3 is about sets of edges; it does not say that a given cost model has such a set as its set of optimal rootings.
- For duplications and losses with positive costs and without transfers, all optimal roots lie together on $G_U$ (the plateau property); see [Optimal rootings of an unrooted gene tree and their NNI update](../unrooted-gene-tree-reconciliation/optimal-rootings-of-an-unrooted-gene-tree-and-their-nni-update.md). This need not hold once transfers are allowed; see [Optimal gene tree rootings need not lie together when transfers are allowed](optimal-rootings-need-not-lie-together-when-transfers-are-allowed.md).
- The size of $SC$ measures how dispersed the optimal roots are: $SC$ has exactly $(n-1)-r$ internal nodes, where $r$ is the number of inner vertices of $G_U$ that lie on a path between two optimal roots.
- $G_U$ has $2n-3$ edges.

These remarks are not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

Fix one optimal rooting $G_e$; the other optimal rootings are re-rootings on edges of $G_e$. Colour red the edges carrying another optimal root and every edge on the path from the root to such an edge, and the others green. A subtree of $G_e$ containing only green edges appears unchanged in every optimal rooting, so its clusters survive in $SC$ and its nodes stay binary; a non-root node whose subtree contains a red edge loses its cluster in the rooting placed on that edge or on one below it. Thus $SC$ has $(n-1) - r$ internal nodes, where $r$ counts non-root internal nodes whose subtree contains a red edge. Each such node has two child edges, so two extra roots can share one affected node, giving $r \ge \lfloor k/2 \rfloor$, with equality for a breadth-first placement of the roots just below the root of $G_e$: go through the internal nodes other than the root in breadth-first order, list for each of them the two edges to its children, and take $e$ and the first $k-1$ edges of this list.

(derived here from the prerequisites; not the source's proof)

Fix $e_0\in R$. The tree $G_{e_0}$ has $n-2$ internal nodes other than the root. If the cluster of such a node $v$ is a cluster of $SC$, then the two edges from $v$ to its children do not lie in $R$, because a root on one of them separates the leaves below $v$. These edges are different for different $v$. So if $SC$ has $m$ internal nodes other than its root, then $2m+k\le2n-3$, which gives $m+1\le(n-1)-\lfloor k/2\rfloor$.

For item 3, root $G_U$ at any edge, order the $n-2$ internal nodes other than the root by the size of their clusters, and take the first $m=n-2-\lfloor k/2\rfloor$ of them. They are closed under passing to internal nodes below. The edges to their children are $2m$ in number, so $2\lfloor k/2\rfloor+1\ge k$ edges remain. A root on any of these remaining edges keeps the chosen $m$ clusters. So the strict consensus for $k$ of these edges has at least $m+1$ internal nodes, and by the bound it has exactly that many.

## Sources

- S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018), Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.

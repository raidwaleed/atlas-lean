# Optimal gene tree rootings need not lie together when transfers are allowed

**Model.** Let $S$ be a finite rooted binary species tree (or host tree) and $G_U$ a finite [unrooted binary tree](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) (the gene tree, or symbiont tree), with a map from the leaves of $G_U$ to those of $S$, and let $d,t,\ell>0$ be the costs of a duplication, a transfer and a loss. For an edge $e$ of $G_U$ let $G_e$ be the rooted binary tree obtained by placing a root on $e$, and let $\mathrm{cost}(e)$ be the least cost of a duplication–transfer–loss reconciliation of $G_e$ with $S$, in the sense of [Reconciliation graph of maximum parsimony DTL reconciliations](../space-of-maximum-parsimony-dtl-reconciliations/reconciliation-graph-of-maximum-parsimony-reconciliations.md). The *optimal rootings* are the edges $e$ of least cost.

**Statement.** There are $S$, $G_U$, a map of the leaves and costs $d,t,\ell>0$ for which the optimal rootings do not form a connected subgraph of $G_U$: some two of them lie on no common path in $G_U$ whose edges are all optimal rootings.

See [Optimal rootings of an unrooted gene tree and their NNI update](../unrooted-gene-tree-reconciliation/optimal-rootings-of-an-unrooted-gene-tree-and-their-nni-update.md) for the optimal rootings without transfers, and [Strict consensus of optimal gene tree rootings](strict-consensus-of-optimal-gene-tree-rootings.md) for a tree that measures how dispersed the optimal rootings are.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Reconciliation graph of maximum parsimony DTL reconciliations](../space-of-maximum-parsimony-dtl-reconciliations/reconciliation-graph-of-maximum-parsimony-reconciliations.md): the reconciliations, their events and their costs.

## Proof depends on

None.

## Expansion

1. Source check: find the place where the article cited below says that the optimal roots need not lie together once transfers are allowed, as shown for host–symbiont cophylogeny, and the work that shows it. Compare its model with the one above.
2. To do: give an explicit gene tree, species tree and costs, with the least cost for every edge.

## Sources

- S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018), <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088, for optimal rootings under duplications, transfers and losses and the failure of the plateau property (not read; unverified).

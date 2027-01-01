# Consensus reconciliation of an unrooted gene tree

Let $G_U$ be a finite unrooted binary gene tree and $S$ a finite rooted binary species tree, with a map from the leaves of $G_U$ to those of $S$ and with fixed nonnegative costs for duplications, transfers and losses. For an edge $e$ of $G_U$ let $G_e$ be the tree rooted on $e$. The *optimal rootings* are the edges $e$ for which the least cost of a duplication–transfer–loss reconciliation of $G_e$ with $S$ is smallest. An *optimal pair* $(e,\Phi)$ consists of an optimal rooting $e$ and a reconciliation $\Phi$ of $G_e$ with $S$ of least cost.

The **consensus reconciliation** of $G_U$ and $S$ consists of the strict consensus $SC$ of the trees $G_e$ over all optimal rootings $e$ and, for every internal node $v$ of $SC$, of two distributions, in which every optimal pair $(e,\Phi)$ counts equally:

- the distribution of the event (speciation, duplication or transfer) that $\Phi$ gives to the node of $G_e$ with the same cluster as $v$;
- the distribution of the vertex of $S$ to which $\Phi$ maps that node.

For every optimal rooting $e$ this node exists in $G_e$, since the clusters of $SC$ are the clusters common to the trees $G_e$ of the optimal rootings $e$.

## Remarks

The same definition applies to every rooted species tree $S$, binary or not, for which the optimal pairs form a finite nonempty set; the rules for events and losses on the page on the reconciliation graph do not use that $S$ is binary.

## Depends on

- [Strict consensus of optimal gene tree rootings](strict-consensus-of-optimal-gene-tree-rootings.md)
- [Reconciliation graph of maximum parsimony DTL reconciliations](../space-of-maximum-parsimony-dtl-reconciliations/reconciliation-graph-of-maximum-parsimony-reconciliations.md): the reconciliations, their events and their costs.

## Proof depends on

None.

## Sources

- S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018), Definitions 1-5, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088 (not read; unverified).

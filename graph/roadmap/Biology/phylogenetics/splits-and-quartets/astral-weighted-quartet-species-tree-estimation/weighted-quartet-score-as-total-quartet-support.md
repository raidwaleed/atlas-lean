# Weighted quartet score and total quartet support

Let $g_1, \dots, g_k$, $k \ge 0$, be unrooted binary gene trees on a finite set $L$ of taxa, and let $S$ be an [unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on $L$. For a four-taxon set $q$ and a resolution $\rho$ of $q$ let $f(q, \rho)$ be the fraction of the loci $i$ whose gene tree $g_i$ [induces](../quartet-support-and-determination-of-trees-by-qu/induces.md) $\rho$ on $q$; for $k = 0$ put $f(q, \rho) = 0$.

**Theorem.** The [weighted quartet score](tripartition-weights-and-the-weighted-quartet-score.md) of $S$ is $k$ times the [total quartet support](../quartet-support-and-determination-of-trees-by-qu/quartet-score.md) $S_f(S)$.

## Proof sketch

On each four-taxon set $q$ the tree $S$ induces exactly one resolution $\rho_q$. The loci whose gene tree agrees with $S$ on $q$ are those whose gene tree induces $\rho_q$; there are $k f(q, \rho_q)$ of them. Sum over $q$.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870) The proof is derived here.

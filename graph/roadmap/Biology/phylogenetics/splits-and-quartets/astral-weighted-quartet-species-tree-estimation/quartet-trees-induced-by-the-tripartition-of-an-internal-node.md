# Quartet trees induced by the tripartition of an internal node

Let $T$ be an [unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on a finite set $L$ of taxa, let $v$ be an internal node of $T$, and let $a, b, c, d \in L$ be distinct taxa. The three branches at $v$ split $L$ into three nonempty parts, the tripartition of $v$. It [induces $ab|cd$ at the pair $\{a, b\}$](tripartition-shared-quartet-count.md) if $a$ and $b$ lie in one part and $c$ and $d$ lie in the other two parts, one in each.

**Theorem.** If the tripartition of $v$ induces $ab|cd$ at $\{a, b\}$, then $T$ [induces](../quartet-support-and-determination-of-trees-by-qu/induces.md) the quartet tree $ab|cd$.

## Proof sketch

Let $e$ be the edge at $v$ that leads into the branch with $a$ and $b$. The leaves beyond $e$ are those of this branch, and $c$ and $d$ are not among them. So $e$ separates $\{a, b\}$ from $\{c, d\}$.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870) The proof is derived here.

# Tripartitions of the internal nodes of an unrooted binary tree

Let $T$ be an [unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on a finite set $L$ of taxa. The three branches at an internal node $v$ split $L$ into three nonempty parts, the **tripartition** of $v$.

**Theorem.** Two different internal nodes of $T$ have different tripartitions, as unordered sets of three parts.

## Proof sketch

Let $v \neq w$ be internal nodes, let $A$ be the part at $v$ of the branch towards $w$, and $B$ the part at $w$ of the branch towards $v$. A leaf outside $A$ lies in another branch at $v$, so the path from $w$ to it passes through $v$, and the leaf lies in $B$. Hence $A \cup B = L$. If both nodes had the same three parts, then $A$ and $B$ would be parts at $v$, and a part at $v$ other than $A$ and $B$ would be empty, which is impossible.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870) The proof is derived here.

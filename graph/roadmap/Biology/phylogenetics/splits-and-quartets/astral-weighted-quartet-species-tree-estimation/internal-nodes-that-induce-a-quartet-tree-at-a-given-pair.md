# Internal nodes that induce a quartet tree at a given pair

Let $T$ be an [unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on a finite set $L$ of taxa, and let $a, b, c, d \in L$ be distinct taxa on which $T$ [induces](../quartet-support-and-determination-of-trees-by-qu/induces.md) the quartet tree $ab|cd$. The tripartition of an internal node [induces $ab|cd$ at the pair $\{a, b\}$](tripartition-shared-quartet-count.md) if $a$ and $b$ lie in one part and $c$ and $d$ lie in the other two parts, one in each.

**Theorem.** There is exactly one internal node of $T$ whose tripartition induces $ab|cd$ at $\{a, b\}$, and exactly one whose tripartition induces it at $\{c, d\}$.

## Remarks

The source's claims beyond the statement above. These two nodes are different, since a tripartition that induces $ab|cd$ at $\{a, b\}$ separates $c$ from $d$. So $ab|cd$ is induced at a pair by exactly two internal nodes.

## Proof sketch

By symmetry take the pair $\{a, b\}$. At such a node $a$, $c$ and $d$ lie in three different branches, so it is the one node that the paths between $a$, $c$ and $d$ have in common. Conversely, let $m$ be that node. Some edge $e$ separates $\{a, b\}$ from $\{c, d\}$. The path from $c$ to $d$ does not use $e$ and contains $m$, so $a$ and $b$ both lie beyond $e$ as seen from $m$, in one branch at $m$; $c$ and $d$ lie in the other two.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870) The proof is derived here.

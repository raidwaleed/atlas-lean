# Upper bound on the reticulation number of many trees

Phylogenetic networks, the trees that they display and the reticulation number $R(\mathcal T)$ of a set $\mathcal T$ of rooted binary phylogenetic trees are defined in [Upper bounds on the reticulation number of three trees](upper-bounds-on-the-reticulation-number-of-three-or-more-trees.md).

**Theorem.** There are a constant $c \gt 0$ and a natural number $m_0$ such that, for every finite set $X$ of $n$ taxa and every set $\mathcal T$ of $m\ge m_0$ rooted binary phylogenetic trees on $X$,

$$R(\mathcal T)\le(m-1)(n-2)-\begin{cases} c\,m^{3/2}, & m\le n(n-1)+\tfrac16,\\ c\,n^3, & \text{otherwise.}\end{cases}$$

The constants $c$ and $m_0$ do not depend on $X$ or on $\mathcal T$.

See [Reticulation number of two trees and of a set of trees containing a given pair](reticulation-number-of-two-trees-and-of-sets-with-a-given-pair.md) for the bound $(m-1)(n-2)$ and for facts on two trees.

## Proof sketch

Let $n\ge2$ and let $\mathcal T$ be nonempty. The networks are tree-child networks built from lineage taxon strings. For one order of the taxa, each tree gives each taxon a string of taxa. For each taxon one takes a common supersequence of the strings that it has in the different trees, made only of taxa that occur in these strings. This yields a network that displays all the trees, and its reticulation number is the total excess length: the sum of the lengths of the supersequences minus $n-1$, which is the sum of the lengths of the strings of a single tree. Many trees force many shared subsequences, which is where the savings of order $m^{3/2}$ and $n^3$ come from.

## Sources

- Yufeng Wu and Louxin Zhang, "Bounding the number of reticulation events for displaying multiple trees in a phylogenetic network", Journal of Computer and System Sciences 152 (2025), 103657, <https://doi.org/10.1016/j.jcss.2025.103657>; numbering as in arXiv:2408.14202: Theorem 5.1.

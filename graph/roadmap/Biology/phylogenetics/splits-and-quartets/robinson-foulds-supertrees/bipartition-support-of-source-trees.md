# Bipartition support of source trees for an unrooted binary tree

Let $X$ be a finite set of taxa and let $\mathcal T=(t_i)_{i\in I}$ be a finite family of unrooted
phylogenetic trees, polytomies and repetitions allowed, whose leaf sets $L(t_i)\subseteq X$ cover
$X$. Write $\mathrm{Bip}(t)$ for the set of bipartitions of a tree $t$, the trivial ones included.

Let $T$ be an [unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
on $X$. A bipartition $[A',B']$ of $t_i$ **supports** $T$ when $T$ has a bipartition $[A,B]$ with

$$A'=L(t_i)\cap A\qquad\text{and}\qquad B'=L(t_i)\cap B.$$

The **bipartition support** of $\mathcal T$ for $T$ is the number of pairs of an index $i\in I$ and a
bipartition of $t_i$ that supports $T$:

$$\sum_{i\in I}\bigl|\{[A',B']\in\mathrm{Bip}(t_i):[A',B']\text{ supports }T\}\bigr|.$$

See
[Resolution of a taxon set induced by a tree](../quartet-support-and-determination-of-trees-by-qu/induces.md)
for trees that induce a family of subsets on a set of taxa, and
[Robinson–Foulds supertree as maximum bipartition support](robinson-foulds-supertree-as-maximum-bipartition-support.md)
for the trees of maximum support.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2.1, the definition before Observation 1,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).

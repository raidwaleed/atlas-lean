# Robinson–Foulds supertree

Let $X$ be a finite set of taxa and let $\mathcal T=(t_i)_{i\in I}$ be a finite family of unrooted
phylogenetic trees, polytomies and repetitions allowed, whose leaf sets $L(t_i)\subseteq X$ cover
$X$. Write $\mathrm{Bip}(t)$ for the set of bipartitions of a tree $t$, the trivial ones included.

Let $T$ be an [unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
on $X$. For $L\subseteq X$, the bipartitions of $T|_L$ are the restrictions $[A\cap L,B\cap L]$, with
both parts nonempty, of the bipartitions $[A,B]$ of $T$. The tree $T$ is a **Robinson–Foulds
supertree** of $\mathcal T$ when it minimizes

$$\mathrm{RF}(T,\mathcal T)=\sum_{i\in I}\bigl|\mathrm{Bip}(T|_{L(t_i)})\,\triangle\,\mathrm{Bip}(t_i)\bigr|$$

over all unrooted binary phylogenetic trees on $X$.

See [Robinson–Foulds distance](../splits-compatibility-ultrametrics-and-upgma/rf-dist.md) for the
distance of two binary trees on the same taxa,
[Robinson–Foulds supertree as maximum bipartition support](robinson-foulds-supertree-as-maximum-bipartition-support.md)
for a description by bipartition support, and
[NP-hardness of the Robinson–Foulds supertree problem](np-hardness-of-the-robinson-foulds-supertree-problem.md)
for the complexity.

## Remarks

The source's claims beyond the statement above. An unrooted phylogenetic tree with at least two leaves, which has no vertices of degree two, is determined by its set of bipartitions, up to an isomorphism that keeps the leaf labels; a tree with one leaf has none. For unrooted trees $T$ and $t$, polytomies allowed, with $\emptyset\ne L(t)\subseteq L(T)$, put $\mathrm{RF}(T,t)=|\mathrm{Bip}(T|_{L(t)})\,\triangle\,\mathrm{Bip}(t)|$; for equal leaf sets this is the Robinson–Foulds distance of $T$ and $t$. For nonempty $L$ the tree $T|_L$ is the minimal subtree of $T$ that spans $L$, with its vertices of degree two
suppressed; if $L$ has one taxon, it has no bipartitions.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).

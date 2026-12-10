# Decisiveness of taxon coverage for all trees and the triple-covering bound

Let $X$ be a set of $n \ge 4$ taxa and let $\mathcal S = \{Y_1, \dots, Y_k\}$ be a **pattern of taxon coverage**: $Y_j \subseteq X$ is the set of taxa with data for locus $j$, $n_j = |Y_j|$ (the pattern may be empty, and the $Y_j$ need not cover $X$). For a phylogenetic $X$-tree $T$ and $Y \subseteq X$, $T|_Y$ is the induced subtree on $Y$. For a binary phylogenetic $X$-tree $T$ and $Y \subseteq X$ with $|Y| \ge 2$, the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the restrictions to $Y$ of the splits of $T$ with both sides nonempty; for $|Y| < 2$, $T|_Y = T'|_Y$ is taken to hold. A collection of trees **defines** $T$ if $T$ is the only phylogenetic $X$-tree displaying all of them (so $T$ is binary).

- $\mathcal S$ is **decisive for** a binary tree $T$ if every binary phylogenetic $X$-tree $T'$ with $T'|_{Y_j} = T|_{Y_j}$ for all $j$ equals $T$.
- $\mathcal S$ is **phylogenetically decisive for all trees** if, for all binary phylogenetic $X$-trees $T, T'$, $T|_Y = T'|_Y$ for every $Y \in \mathcal S$ implies $T = T'$.

Only binary trees are compared. For $n \ge 4$ this agrees with asking that $T$ be the only phylogenetic $X$-tree, binary or not, that displays the $T|_{Y_j}$, with $X$ the union of the loci; for $n \le 3$ it does not, since any two binary trees are then equal.

**Necessary condition (triples).** If $\mathcal S$ is decisive for all trees, then every 3-subset of $X$ is contained in some $Y_j$.

**Sufficient condition (a reference taxon).** If $x_0 \in X$ and every 4-subset of $X$ containing $x_0$ lies in some $Y_j$, then $\mathcal S$ is decisive for all trees. The taxon $x_0$ need not lie in every $Y_j$.

**Theorem 1 (locus-number lower bound).** If $\mathcal S$ is phylogenetically decisive for all trees, then

$$\sum_{j=1}^{k} \binom{n_j}{3} \;\ge\; \binom{n}{3}.$$

In particular, if every $n_j \le m$, then $k \binom{m}{3} \ge \binom{n}{3}$ (also for $m < 3$), roughly $(n/m)^3$ loci, and if every $n_j = 4$, then $4k \ge \binom{n}{3}$.

## Depends on

- [An unrooted binary tree is determined by its quartets](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/iso-of-displays-quartet-iff.md)

## Expansion

If some triple $\{a, b, c\}$ lies in no $Y_j$, take a tree $T$ containing the pendant subtree $((a,b),c)$ and replace it by $((a,c),b)$ to obtain $T' \ne T$; every induced subtree $T|_{Y_j}$ misses at least one of the three and is unchanged, so decisiveness fails (this is Lemma 6.2.1 of Humphries, as cited in the source). Hence the $\sum_j \binom{n_j}{3}$ triples covered by the loci must include all $\binom{n}{3}$ triples, which is Theorem 1. For the sufficient condition, two binary trees $T, T'$ with the same induced subtrees on the loci agree on every quartet containing $x_0$, since each such 4-set lies in a locus; a binary tree is determined by its quartets containing one taxon, so $T = T'$. For a single tree the bound comes from the fact that a defining collection must contribute at least $n-3$ internal edges in total, and $T|_{Y_j}$ has at most $\max(n_j - 3, 0)$ of them.

## Remarks

The source's claims beyond the statement above.

- Four-block criterion (Methods, Context 1): the source credits Steel and Sanderson (its reference [44]) with exact conditions for a pattern of taxon coverage $\mathcal S$ to be decisive for all unrooted trees. In short, for each partition of the label set into four blocks, some set in $\mathcal S$ must contain four taxa that lie in four different blocks.
- A single tree (same section): decisiveness for one given tree has a similar necessary condition. If $\mathcal S = \{Y_1, \dots, Y_k\}$ is phylogenetically decisive for $T$, then $\sum_{j=1}^{k} (n_j - 3) \ge n - 3$ (the source's (2)). The source derives this from the bound that $\iota(T_j)$, in its notation, is at most the number of leaves of $T_j$ minus 3. In this form the inequality needs $n_j \ge 3$ for every $j$. In general, leave out the loci with fewer than three taxa, which do not distinguish any two trees; the bound is then $\sum_{j=1}^{k} \max(n_j - 3, 0) \ge n - 3$.
- Quadruples (Methods, "Definitions"): for one tree, $n - 3$ quadruples (sets of four taxa) are enough, since every binary phylogenetic tree $T$ has a set $\mathcal S$ of just this size that is decisive for $T$ (the source's reference [47]). A set of quadruples that is decisive for all trees, however, needs a size at least cubic in $n$, which the source deduces from its Theorem 1.
- Rooted trees (Methods, "Definitions"): the source defines its notions for unrooted trees only, instead of treating rooted and unrooted phylogenetic trees one by one. The corresponding definitions for rooted trees need no further work, because every rooted tree on a set of $n$ taxa can be seen as an unrooted phylogenetic tree on $n + 1$ taxa. The added taxon is then a fixed outgroup that serves as reference, real or hypothetical.
- Approximate loci counts (Methods, "Context 1"): as a rough rule, if each locus has data for a fraction $f = m/n$ of the taxa, then decisiveness for all trees needs at least $(1/f)^3$ loci, and decisiveness for one given tree needs at least $1/f$ loci. For one given binary tree this order is also enough if the loci are chosen for the tree: for $4 \le m \le n$, divide its $n - 3$ decisive quadruples into groups of at most $\lfloor m/4 \rfloor$ and take the union of each group as one locus; that gives $\lceil (n-3)/\lfloor m/4 \rfloor \rceil$ loci with at most $m$ taxa each (derived here; not from the source). A badly chosen pattern can fail however many loci it has, for example if every locus omits the same taxon.

## Sources

- M. J. Sanderson, M. M. McMahon, M. Steel, "Phylogenomics with incomplete taxon coverage: the limits to inference", BMC Evolutionary Biology 10:155 (2010), Methods ("Definitions" and Context 1: Theorem 1, Inequalities (1)-(3)) and the Appendix proof of Theorem 1, <https://doi.org/10.1186/1471-2148-10-155>, PMCID PMC2897806.
- P. J. Humphries, *Combinatorial aspects of leaf-labelled trees*, PhD thesis, University of Canterbury (2008), Lemma 6.2.1 (reference [48] of the paper).

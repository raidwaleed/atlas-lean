# Rooted species tree identifiable from unrooted weighted gene trees

Without a molecular clock, the rooted topology of a species tree is determined by the law of the leaf-to-leaf distances of a single gene tree drawn from the multispecies coalescent with rate-weighted branch lengths, even though no gene root is observed.

**Setting.** A [species tree](../../../../coalescent-theory/multispecies-coalescent/species-tree.md) $T$ on the taxa $\{1, \dots, n\}$ is a rooted binary tree whose internal branches carry lengths in coalescent units. It is [admissible](../../../../coalescent-theory/multispecies-coalescent/admissible.md) when each taxon labels exactly one leaf and every internal branch below the root has positive length. It is completed by positive pendant lengths $\tau_i$, one for the branch incident to each leaf $i$, and by mutation rates $\mu_C > 0$ indexed by the [clusters](../../../../coalescent-theory/multispecies-coalescent/clusters.md) $C$ of $T$, that is, by the branches, including the ancestral population above the root. The rates may vary independently among branches, so there is no molecular-clock hypothesis.

One gene is sampled per species. Its gene tree is drawn from the [weighted multispecies coalescent](weighted-gene-prob.md):
- Within each branch of $T$, Kingman's coalescent runs for the branch's length: while $k \ge 2$ lineages remain, the next merger comes after an exponential holding time of rate $\binom{k}{2}$ and joins a uniformly chosen pair; a lone lineage crosses the rest of the branch without a merger.
- Daughter populations evolve independently.
- The ancestral population runs until one lineage remains.
- Each segment of a lineage in branch $C$ contributes its duration times $\mu_C$ to the distance between leaves $a$ and $b$ whenever the lineage carries exactly one of them.

The observable is the joint law of the [array](gene-distances.md) $(\delta_{ab})_{a,b}$ of all leaf-to-leaf distances.

**Theorem.** Let $n \ge 3$, and let $(T_1, \tau^{(1)}, \mu^{(1)})$ and $(T_2, \tau^{(2)}, \mu^{(2)})$ be admissible species trees with positive pendant lengths and positive rates on their clusters. If their weighted multispecies coalescents give the same joint law of all leaf-to-leaf distances, then $T_1$ and $T_2$ have the same clusters, that is, the same rooted topology.

## Remarks

The source's claims beyond the statement above. Its proof works with three taxa at a time (Section 3.1, Propositions 1 and 2). For any two vertices $a$ and $b$ of the species tree, let $d(a, b)$ be the sum of branch length times mutation rate along the path of the tree between them. In particular, $d(r, i)$ is the distance from the root $r$ to the leaf $i$. For three taxa let $m_{ij}$ be the median of $\delta_{ij}$. For every permutation $(x, y, z)$ of the taxa the event

$$
A = \{\delta_{xy} \le m_{xy},\ \delta_{xz} > m_{xz},\ \delta_{yz} > m_{yz}\}
$$

has positive probability and forces the rooted gene-tree topology $xy|z$, in which $x$ and $y$ form the cherry. On $A$ the paths from $x$ and from $y$ to $z$ coincide above the common ancestor of $x$ and $y$, so that part cancels in the difference, and

$$
\mathbb{E}[\delta_{xz} - \delta_{yz} \mid A] = d(r, x) - d(r, y).
$$

These differences determine the numbers $d(r, i)$ up to a common constant, which is enough to correct for the missing clock (the Farris transform): if $o$ is a taxon with the largest $d(r, o)$, the corrected distances $\delta_{xy} + 2d(r, o) - d(r, x) - d(r, y)$ for distinct taxa $x$ and $y$, with zero on the diagonal, form an ultrametric with the rooted topology of the gene tree. Their law gives the rooted topology of the species tree on each triple of taxa, and so the rooted topology of the whole tree.

## Sources

- G. Dasarathy, E. Mossel, R. Nowak, S. Roch, "Coalescent-based species tree estimation: a stochastic Farris transform", arXiv:1707.04300 (2017): Theorem 3 (identifiability of the rooted species tree from unrooted weighted gene trees), Propositions 1–2 (fixing the rooted gene-tree topology and the height-difference formula). <https://doi.org/10.48550/arXiv.1707.04300> Published version: Journal of Mathematical Biology (2022), <https://doi.org/10.1007/s00285-022-01731-5>.

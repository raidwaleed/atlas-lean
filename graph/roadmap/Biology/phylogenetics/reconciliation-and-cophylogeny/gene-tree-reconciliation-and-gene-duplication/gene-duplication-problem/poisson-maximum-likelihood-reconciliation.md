# Poisson maximum likelihood reconciliation

**Reconciliations.** Let $S$ (the species tree) and $G$ (the gene tree) be finite [rooted binary trees](../lcareconciliation/rooted-bin-tree.md): every vertex has no child or exactly two. Each leaf of $G$ is labelled by a leaf of $S$; several leaves of $G$ may have the same label. Let $m^*:V(G)\to V(S)$ be the [LCA map](../lcareconciliation/is-lcareconciliation.md), which sends a leaf to its label and an internal vertex to the least common ancestor of the images of its children. An internal vertex $g$ of $G$ is an *lca-speciation* if no child of $g$ is mapped to $m^*(g)$ by $m^*$. A *reconciliation* is a pair $R=\langle m,\Sigma\rangle$, where $m:V(G)\to V(S)$ sends each leaf to its label and respects ancestry (if $g$ is an ancestor of $g'$, then $m(g)$ is $m(g')$ or an ancestor of it), and $\Sigma$ is a set of lca-speciations with $m(g)=m^*(g)$ for $g\in\Sigma$. The elements of $\Sigma$ are the speciations of $R$, and every other internal vertex of $G$ is a duplication. For $s\in V(S)$ let $\mathrm{dup}_R(s)$ and $\mathrm{spec}_R(s)$ be the numbers of duplications and of speciations $g$ with $m(g)=s$, and let $\kappa_R(s)$ be the number of internal vertices of $G$ that $m$ maps to $s$ or a descendant of $s$.

**Likelihood.** Let $\lambda\ge0$ be a duplication rate and let $|s|\ge0$ be the length of the branch of $S$ that ends at $s$, also for the root. Put

$$
p(s,d)=e^{-\lambda|s|}\frac{(\lambda|s|)^d}{d!},\qquad d=0,1,2,\ldots,
$$

with $0^0=1$. The likelihood of $R$ is

$$L(R)=\prod_{s\in V(S)}p\big(s,\mathrm{dup}_R(s)\big).$$

**Table.** Let $s\in V(S)$ and let $\kappa\ge0$ be an integer. For a leaf $s$ put $M(s,\kappa)=p(s,\kappa)$. For an internal vertex $s$ with children $s_1,s_2$, call $\langle\sigma,\kappa_1,\kappa_2\rangle$ *acceptable* if one reconciliation $R$ has $\mathrm{spec}_R(s)=\sigma$, $\kappa_R(s_1)=\kappa_1$ and $\kappa_R(s_2)=\kappa_2$, and put

$$
M(s,\kappa)=\max\, p\big(s,\kappa-\sigma-\kappa_1-\kappa_2\big)\,M(s_1,\kappa_1)\,M(s_2,\kappa_2),
$$

the maximum over the acceptable triplets with $\sigma+\kappa_1+\kappa_2\le\kappa$; it is $0$ if there are none.

**Theorem.** Suppose that some reconciliation $R$ follows maximizing choices in the table, that is, for every internal vertex $s$ of $S$ with children $s_1,s_2$,

$$
M\big(s,\kappa_R(s)\big)=p\big(s,\mathrm{dup}_R(s)\big)\,M\big(s_1,\kappa_R(s_1)\big)\,M\big(s_2,\kappa_R(s_2)\big).
$$

Then $M(\mathrm{root}(S),|L(G)|-1)$, where $|L(G)|$ is the number of leaves of $G$, is the greatest value of $L$ over all reconciliations, and it is attained.

See [Work bound for the reconciliation table](work-bound-for-the-reconciliation-table.md) for the size of the computation, [Optimality of a reconciliation by branch and bound](optimality-of-a-reconciliation-by-branch-and-bound.md) for the case without such a reconciliation, and [Reconciliations and embeddings of a gene tree into a species tree](reconciliations-and-embeddings-of-a-gene-tree.md) for the pairs $\langle m,\Sigma\rangle$ that come from embeddings.

## Remarks

- In the source, a species tree is a gene tree with uniquely labelled leaves, and gene trees are rooted and binary.
- In the model behind the likelihood, duplications occur at a constant rate $\lambda$, and the number of duplications on a branch of length $\tau$ has the Poisson law with mean $\lambda\tau$. So $p(s,d)$ is the probability of $d$ duplications on the branch that ends at $s$. Unlike birth–death models, the model places duplications as independent counts on the branches of the species tree.
- An *optimal reconciliation* is one that maximizes $L$ over all reconciliations of $G$ and $S$.
- In the table, $\kappa$ stands for the number of duplications and speciations placed in the subtree of $S$ at $s$, $\sigma$ for the number of speciations mapped to $s$, and $\kappa-\sigma-\kappa_1-\kappa_2$ for the number of duplications on the branch that ends at $s$.
- The hypothesis of the theorem says that at least one duplication–speciation setting $\langle\mathrm{dup},\mathrm{spec}\rangle$ reconstructed from the table by maximizing choices is realized by some reconciliation.
- The table is exact whenever the locally optimal counts glue into a global reconciliation, which in simulations failed in only 0.1–0.4% of random gene trees.
- A binary gene tree with $|L(G)|$ leaves has $|L(G)|-1$ internal vertices, each a duplication or a speciation. This is why the table is read at $\kappa=|L(G)|-1$.
- Without the hypothesis, the table entry at the root is still an upper bound for $L$. At each internal vertex the counts of a reconciliation give an acceptable triplet, so the entry $M(s,\kappa_R(s))$ is at least the product of the factors $p$ of $R$ at $s$ and at its descendants, by induction from the leaves of $S$.
- For a leaf $s$ of $S$ the equation in the hypothesis would read $M(s,\kappa_R(s))=p(s,\mathrm{dup}_R(s))$. It always holds, because no speciation is mapped to a leaf.
- The Poisson form of $p$ plays no role in the argument: the table and the theorem make sense for any nonnegative weights $p(s,d)$, and the bound and the equality at $R$ follow in the same way.

These remarks are not part of the formal statement.

## Sources

- P. Górecki, G. J. Burleigh, O. Eulenstein, "Maximum likelihood models and algorithms for gene tree evolution with duplications and losses", BMC Bioinformatics 12 (Suppl 1): S15 (2011), Definitions 1–3, Eq (1), Algorithm DP1 (Eq 2), Theorem 1 and Lemmas 1–2, <https://doi.org/10.1186/1471-2105-12-s1-s15>, PMCID PMC3044269.

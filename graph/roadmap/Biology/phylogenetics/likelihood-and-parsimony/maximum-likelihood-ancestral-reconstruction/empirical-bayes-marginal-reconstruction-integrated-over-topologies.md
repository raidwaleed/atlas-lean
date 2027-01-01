# Empirical Bayes marginal reconstruction integrated over topologies

**Setting.** $d$ is an alignment column (the observed states at the leaves), $m$ a substitution model with equilibrium frequencies $\pi$, $t$ a tree topology with branch lengths and model parameters $\theta$. For an ancestral node, defined on every topology as the most recent common ancestor of a fixed set of descendant taxa, let $L(d \mid a, m, t, \theta)$ be the conditional likelihood of $d$ given state $a$ at that node.

**Marginal (empirical Bayes) posterior on one topology.** With $\hat\theta_t$ the maximum-likelihood parameters on $t$, the weight $\pi_a$ of state $a$ and the likelihood weight $L(d \mid a, m, t, \hat\theta_t)$ of the column,

$$\Pr(a \mid d, m, t, \hat\theta_t) = \frac{\pi_a\, L(d \mid a, m, t, \hat\theta_t)}{\sum_{b} \pi_b\, L(d \mid b, m, t, \hat\theta_t)} \qquad \text{(Eq. 1)},$$

the sum running over the 4 nucleotides or 20 amino acids. The $\pi_a$, the transition weights and the leaf weights are probabilities in the source, and are read as probabilities wherever this page speaks of probabilities. The definition takes them from any semifield, and it reads a quotient with denominator $0$ as $0$.

**Topological empirical Bayes (TEB).** Integrating over a finite set of topologies, weighted by an alignment $D$ on the same leaves,

$$\Pr_{\mathrm{TEB}}(a \mid d, D, m) = \sum_{t} P_{\mathrm{EB}}(t \mid D)\,\Pr(a \mid d, m, t, \hat\theta_t) \qquad \text{(Eq. 2)},$$

where $P_{\mathrm{EB}}(t \mid D) \propto \Pr(t)\,L(D \mid t, \hat\theta_t)$ is the empirical Bayes posterior of $t$ given $D$, using the ML parameters on each tree, $\Pr(t)$ being the prior weight of $t$ and $L(D \mid t, \hat\theta_t)$ the product of the likelihoods of the columns of $D$. The source has the case in which $D$ is the column $d$, read as an alignment with one site: its weight is $P_{\mathrm{EB}}(t \mid d, m, \hat\theta_t)$. In general $D$ is a parameter of its own, for example the whole alignment, and the weights it gives need not be those of $d$.

## Informally uses

- [The site likelihood by pruning](../felsenstein-s-pruning-algorithm/likelihood-eq-sum-prune.md), for the likelihood of the data on each topology.

## Remarks

The source's claims beyond the statement above:

- Hanson-Smith, Kolaczkowski and Thornton ("Ancestral State Reconstruction Algorithms") on the reconstructed state: it is the one with the largest posterior probability, that is, a [state maximizing](argmax-state.md) the posterior. The ML state assignment picks the state whose prior-weighted likelihood is highest, which necessarily also has the highest PP; the approach using the ML tree alone is called the ML method, and the one integrating over trees the TEB method.
- The same section on Eq. 2: the source gives Eq. 3 as the expression used by Huelsenbeck and Bollback (2001) and Pagel et al. (2004) for reconstructions integrated over topologies, and states that Eqs. 2 and 3 are equivalent. Eq. 3 uses the maximum-likelihood parameters on each topology rather than integrating over them. The equality is proved for topologies [weighted by the column itself](teb-posterior-column.md), if the column has nonzero likelihood on each of them.
- The same paper (Abstract, and the section on the trade-off) on robustness: in simulations with both simple four-taxon and empirically derived uncertainty, the TEB and ML methods almost always choose the same state, and integrating over topologies does not make the reconstruction more accurate. The source explains this by the conditions that produce the data. Where they leave the phylogeny uncertain, the plausible trees have the same ancestral state; where the trees have different ancestral states, there is little or no doubt about the phylogeny.

Eq. 1 is Bayes' theorem at one node with the equilibrium distribution as prior: $L(d \mid a, \dots)$ is computed by Felsenstein pruning, which keeps the node's state fixed and sums over the states at all other internal nodes; normalizing $\pi_a\, L(d \mid a, \dots)$ over $a$ then gives the posterior, if the denominator is not $0$. This differs from joint reconstruction (Pupko's algorithm), which maximizes over all internal states simultaneously. When $d$ is a column of $D$, Eq. 2 is the law of total probability over topologies with tree weights from the empirical Bayes posterior. The trade-off reported by the source explains why integration rarely matters: the per-tree posteriors disagree mainly where long branches make the column informative about the topology, and then one tree dominates the mixture; where the topology is uncertain, the competing trees imply the same ancestral state.

## Sources

- V. Hanson-Smith, B. Kolaczkowski, J. W. Thornton, "Robustness of ancestral sequence reconstruction to phylogenetic uncertainty", Molecular Biology and Evolution 27(9) (2010) 1988–1999, section "Ancestral State Reconstruction Algorithms" (Eqs. 1–3) and section "An Intrinsic Trade-off Explains Why Incorporating Uncertainty Does Not Affect ASR", <https://doi.org/10.1093/molbev/msq081> (PMC2922618).
- Z. Yang, S. Kumar, M. Nei, "A new method of inference of ancestral nucleotide and amino acid sequences", Genetics 141 (1995) 1641–1650.

# Semi-linear weights from recombination probabilities

Let $V$ be a set of $n \ge 0$ biallelic markers on one linkage group of a doubled-haploid, backcross, haploid or recombinant inbred line mapping population, and let the bijection $r \colon V \to \{1, \dots, n\}$ give their order on the chromosome. For different markers $i$ and $j$, let $P_{i,j} = P_{j,i} \in [0, \tfrac12]$ be the probability that an individual is recombinant between $i$ and $j$. Suppose that this probability is at most as large for an enclosed pair as for the pair that encloses it, which is the basic genetic law behind the method:

$$
P_{i,j} \le P_{a,b} \qquad\text{whenever } r(a) \le r(i) < r(j) \le r(b).
$$

**Theorem.** Let $I \subseteq [0, \tfrac12]$ contain all $P_{i,j}$ with $i \ne j$, and let $f \colon I \to \mathbb{R}$ be nondecreasing. Then the weight $w(\{i,j\}) = f(P_{i,j})$, with any values for $i = j$, is [semi-linear](semi-linear-weight.md) for the order $r$. In particular the following weights are semi-linear for $r$:

1. $P_{i,j}$;
2. $\log P_{i,j}$, if $P_{i,j} > 0$ for all $i \ne j$;
3. $-\bigl[P_{i,j} \log P_{i,j} + (1 - P_{i,j}) \log (1 - P_{i,j})\bigr]$, where $0 \log 0 = 0$.

See [Optimal marker order for semi-linear weights](semi-linear-weights-and-the-minimum-spanning-tree-marker-order.md) for the use of these weights.

## Remarks

The source's claims beyond the statement above. In a doubled-haploid population genotyped on $m \ge 1$ individuals, the number $d_{i,j}$ of recombinants is the Hamming distance between the genotype rows of $i$ and $j$. If the individuals are independent, $d_{i,j}/m$ is the maximum-likelihood estimate of $P_{i,j}$ over $[0, 1]$, as for [Bernoulli samples](../../../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/bernoulli-mle/bernoulli-family-dens-is-max-on.md); over $[0, \tfrac12]$ it is the smaller of $d_{i,j}/m$ and $\tfrac12$. Markers with $d_{i,j} = 0$ (co-segregating) are collapsed first, so that the logarithms are defined. Substituting $d_{i,j}/m$ gives the approximate weights $d_{i,j}/m$ (equivalent to the SARF/COUNT criterion), $\log(d_{i,j}/m)$ (log PARF), and the binary-entropy weight (negative log-likelihood ML criterion, over $[0, 1]$). These need not be semi-linear, because two recombinations can cancel. For fixed recombination probabilities and clean, large samples of independent individuals they are nearly so, with high probability, since the estimates are then close to the probabilities. If moreover $P_{i,j} < P_{a,b}$ whenever the pair $a,b$ encloses a different pair $i,j$, they are semi-linear with a probability that tends to $1$ as $m$ grows. Added here are: the range $[0, 1]$ and the smaller value over $[0, \tfrac12]$, the independence of the individuals, the reason for collapsing markers, that the weights need not be semi-linear and why, the fixed probabilities, the restriction to high probability, the reason why the weights are then nearly semi-linear, and the strict inequalities with the probability that tends to $1$.

With noisy or missing genotypes the minimum spanning tree is used as a starting point and refined by local TSP heuristics (2-opt and related moves).

## Expansion

This is the idea of the proof, and it is not part of the statement. The first claim is the composition of the assumed inequality with $f$. The identity and the logarithm are increasing. The function $h(p) = -[p \log p + (1-p) \log (1-p)]$ is continuous on $[0, \tfrac12]$ with $h'(p) = \log \frac{1-p}{p} > 0$ for $0 < p < \tfrac12$, so it is increasing there.

## Depends on

- [Semi-linear edge weights for a marker order](semi-linear-weight.md)

## Proof depends on

None.

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (genotyping data and objective functions; ordering markers), <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.

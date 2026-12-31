# Family size in the Eldon–Wakeley model

Consider one step of a modified Moran model in a haploid population of size $N\ge 2$. Choose one parent uniformly. Its family size $U$ counts the surviving parent as well as its $U-1$ new offspring. Those offspring replace $U-1$ individuals sampled uniformly without replacement from the other $N-1$ members of the population. The remaining $N-U$ individuals survive.

Let $\gamma>0$ and $0<\psi<1$, with $N\psi$ an integer at least $2$. The Eldon–Wakeley family-size law is

$$
\mathcal L(U)=(1-N^{-\gamma})\,\delta_2+N^{-\gamma}\,\delta_{N\psi},
$$

where $\delta_j$ denotes unit mass at $j$. The ordinary event gives one new offspring. The other event gives $N\psi-1$ new offspring. If $N\psi=2$, both choices give the same family size.

## Depends on

- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)

## Proof depends on

None.

## Related results

- [Modified Moran model with variable population size](../coalescent-limits-of-cannings-models/time-changed-lambda-coalescents/modified-moran-model-with-variable-population-size.md): the fixed-size step there allows a general family-size law.

## Sources

- B. Eldon and J. Wakeley, [*Coalescent processes when the distribution of offspring number among individuals is highly skewed*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1456405/), *Genetics* 172 (2006), 2621–2633, Methods and Results, opening paragraph for the surviving parent and the replacements; Mathematical analysis of ancestral limit processes, paragraph immediately after (7), for the two event probabilities, family sizes and integer restriction.

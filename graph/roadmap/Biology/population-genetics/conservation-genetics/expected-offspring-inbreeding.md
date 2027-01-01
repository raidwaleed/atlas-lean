# Expected offspring inbreeding under independent parental sampling

Let $n\ge 1$ candidate parents in one [pedigree](../../quantitative-genetics/pedigree-kinship-and-inbreeding/pedigree.md) have fixed [gene-dropping kinships](../../quantitative-genetics/pedigree-kinship-and-inbreeding/gene-drop-kinship.md) $F_{ij}$,
including the self-kinships $F_{ii}$. Here $F$ is the kinship matrix, not
the additive relationship matrix $2F$.

Draw the two parents $I,J$ independently with replacement from the same
contribution vector $c\in\mathbb R^n$, with $c_i\ge 0$ and $\sum_i c_i=1$.
The ordered pair $(i,j)$ has probability $c_i c_j$. This allows selfing
and imposes no separate sex roles.

Let $F_{\rm offspring}$ be the [gene-dropping inbreeding coefficient](../../quantitative-genetics/pedigree-kinship-and-inbreeding/inbreeding.md) of an
offspring of the sampled parents, added to the pedigree.
Its [expectation](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md) over the parental draws is the [weighted mean kinship](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship.md)

$$\mathbb E[F_{\rm offspring}]=\sum_{i,j}c_i c_j F_{ij}=c^\top F c.$$

The statement can be derived from [inbreeding as the kinship of the parents](../../quantitative-genetics/pedigree-kinship-and-inbreeding/inbreeding-of-parents-eq-some.md),
the remark below and [the weighted mean kinship as a sum over ordered pairs](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship-eq-sum.md).

## Remarks

Consider $F_{\rm offspring}$. Its value for parents $i,j$ is $F_{ij}$, since in the
pedigree with the offspring this coefficient is the kinship of $i$ and $j$, and adding the offspring to the pedigree does not
change the kinships of the candidates.

## Sources

- [Background on optimal contributions with constrained coancestry](optimal-parental-contributions.md#sources).

# Total mass and linear moment of three inbreeding weights

Let $p,F\in\mathbb R$ and $q=1-p$. In order of increasing additive
genotype score $0,1,2$, assign the weights

$$
w_0=q^2+Fpq,\qquad w_1=2pq(1-F),\qquad w_2=p^2+Fpq.
$$

The total weight and the weighted sum of the scores are independent of
$F$. Their values are

$$
w_0+w_1+w_2=1,\qquad w_1+2w_2=2p.
$$

These polynomial identities require no sign conditions on the weights
and include $p=0$ and $p=1$.

## Depends on

- [Additive genotype score](score.md), for the order and values of the scores.
- The real numbers with their [commutative ring operations](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md).

## Proof depends on

- The affine identity for arbitrary real genotype values in `Domains.Biology.PopulationGenetics.InbreedingMeanFitness.meanFitness_inbreeding`, with the genotype classes in order of decreasing score.

## Expansion

Distinguish the constant score function giving total mass from the
additive score function giving the first moment.

## Related topics

- [Genotype frequencies of an inbred individual](../../../population-genetics/inbreeding-and-regular-systems-of-mating/genotype-frequencies-under-inbreeding.md), for the probability interpretation when $0\le p,F\le1$.
- [Mean fitness is linear in the inbreeding coefficient](../../../population-genetics/inbreeding-and-regular-systems-of-mating/mean-fitness-under-inbreeding.md), for the affine formula in the probability model.

## Sources

- Both identities are derived here. The [additive genotype score](score.md) supplies the scoring convention. A standalone check accompanies the derivation in the introducing commit (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

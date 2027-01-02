# Central second moment of the three additive scores

Let $p,F\in\mathbb R$ and put $q=1-p$. For the additive genotype scores
$0,1,2$, respectively, use the weights

$$
w_0=q^2+Fpq,\qquad w_1=2pq(1-F),\qquad w_2=p^2+Fpq.
$$

The weighted second moment about $2p$ satisfies

$$
(0-2p)^2w_0+(1-2p)^2w_1+(2-2p)^2w_2=2pq(1+F).
$$

This is a polynomial identity even when the weights are signed. It gives
zero at $p=0$ and $p=1$, and specializes to $2pq$ at $F=0$ and to $4pq$
at $F=1$. It does not assert nonnegativity for arbitrary real parameters.

## Depends on

- [Additive genotype score](score.md), for the real values of the three scores.
- The real numbers with their [commutative ring operations](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md).

## Proof depends on

- [Total mass and linear moment of three inbreeding weights](total-mass-and-linear-moment-of-three-inbreeding-weights.md), for centering the second moment.
- The affine identity for arbitrary real genotype values in `Domains.Biology.PopulationGenetics.InbreedingMeanFitness.meanFitness_inbreeding`, for the weighted sum of squared scores.

## Expansion

Separate the raw second moment from the passage to the moment about $2p$.
Neither calculation requires division by $pq$.

## Related topics

- [Genotype frequencies of an inbred individual](../../../population-genetics/inbreeding-and-regular-systems-of-mating/genotype-frequencies-under-inbreeding.md), for the model in which this moment is a variance.
- [Mean fitness is linear in the inbreeding coefficient](../../../population-genetics/inbreeding-and-regular-systems-of-mating/mean-fitness-under-inbreeding.md), for the affine formula in the probability model.

## Sources

- The identity is derived here. The [additive genotype score](score.md) supplies the scoring convention. A standalone check accompanies the derivation in the introducing commit (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

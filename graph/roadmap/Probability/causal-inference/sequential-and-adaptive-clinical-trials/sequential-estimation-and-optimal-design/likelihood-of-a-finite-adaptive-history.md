# Likelihood of a finite adaptive history

In the adaptive experiment model, fix hypotheses $i\ne j$ and one policy, the same under both. At any finite $n\ge0$ the two laws of $H_n=((U_t,Y_t))_{t=1}^n$ are mutually absolutely continuous. Under either law, almost surely,

$$Z_{ij}(n)=\log\frac{L_i(n)}{L_j(n)}=\sum_{t=1}^n\ell_{ij}^{U_t}(Y_t).$$

For every $B\in\mathcal F_n=\sigma(H_n)$,

$$\mathbb P_j(B)=\mathbb E_i[\mathbf1_B e^{-Z_{ij}(n)}].$$

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Filtration of the first $n$ observations](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Domination of null sets](../../../../MeasureTheory/absolute-continuity-densities/absolute-continuity-of-measures/domination-of-null-sets.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md): use the product observation space for a fixed sequence of choices.
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md): the history laws are the images by $H_n$.

## Proof depends on

- [A nonnegative function with finite integral is finite almost everywhere](../../../concentration-inequalities/markov-s-inequality/ae-lt-top.md): each observation density integrates to one.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): test the conditional probability of the next choice and observation on an event about the prefix.
- [Uniqueness from measurable rectangles](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-uniqueness.md): for a fixed word the distribution on its observation coordinates is a subprobability measure. At the last step it is the product of the prefix measure weighted by the last choice probability and the last observation law.
- [A product of measures with densities](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/pi-with-density.md): append one observation at a time. Relative to the prefix reference measure times $\mu_{e_n}$, the new density is the weighted prefix density times $p_r^{e_n}$ under hypothesis $r$.
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): weighting the prefix law by $q_n(e_n\mid H_{n-1})$ multiplies its density by this factor.
- [Absolute continuity of finite products of probability measures](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/pi-absolutely-continuous-fintype.md): the two products of observation laws along a fixed word dominate one another, by applying the statement in both directions.
- [Absolute continuity between two weighted measures is a support condition](../../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-ac-iff-support-imp.md): the observation product densities therefore have the same positivity set up to a null set. Multiplying both by the same policy weight preserves this property.
- [Real logarithm of a finite product](../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md): after cancellation the factors are positive and finite almost surely. Take the logarithm of their product.
- [Change of measure for the extended log-likelihood ratio](../../../../InformationTheory/channel-coding/one-shot-achievability-bounds/change-of-measure-for-the-extended-log-likelihood-ratio.md): use the event indicator on histories. Mutual absolute continuity removes the restriction to finite log ratios up to null sets.

## Expansion

Use finite versions of the densities, changing them on reference-null sets if necessary. Fix a word $e=(e_1,\ldots,e_n)$. Use the **joint** mass of this word and observations in a set, not the law conditional on the whole word. Under $r=i,j$ denote this measure by $M_r^e$. For prefix $e^-$ and an observation rectangle $A\times C$ separating the last round, the model gives

$$M_r^e(A\times C)=\left(\int_A q_n(e_n\mid H_{n-1})\,dM_r^{e^-}\right)P_r^{e_n}(C).$$

Starting with unit mass at the empty history, this yields density $L_r(n)$ on the word relative to $\bigotimes_t\mu_{e_t}$. The sum of these reference measures over the disjoint words is finite. On the common positive support the policy factors cancel, even though later choices depend on earlier observations. A zero policy factor gives zero mass under both laws and is never divided out. At $n=0$ the likelihoods are one and the sum is empty.

## Sources

- The result is derived here.

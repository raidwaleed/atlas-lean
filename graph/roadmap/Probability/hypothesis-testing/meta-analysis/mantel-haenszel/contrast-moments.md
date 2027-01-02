# Moments of the stratified cross-product contrast

Take $K\ge 1$ independent tables under the [conditional law](conditional-law.md) with common
$\psi>0$, fixed integer totals $T_i\ge 2$, case counts $N_i$ and exposed counts $M_i$ between
$0$ and $T_i$ inclusive. In table $i$, $A_i$ counts exposed cases, $B_i=N_i-A_i$,
$C_i=M_i-A_i$ and $D_i=T_i-N_i-M_i+A_i$. Set

$$F_i=A_iD_i-\psi B_iC_i,\qquad U=\sum_{i=1}^K F_i/T_i.$$

Under this fixed-margin distribution, $\mathbb E F_i=0$ for each $i$, and

$$\mathbb E U=0,\qquad \operatorname{Var}(U)\le \psi\max(1,\psi)\sum_{i=1}^K T_i.$$

Under the null $\psi=1$, write

$$e_i=\frac{N_iM_i}{T_i},\qquad v_i=\frac{N_i(T_i-N_i)M_i(T_i-M_i)}{T_i^2(T_i-1)}.$$

Then $U=\sum_i(A_i-e_i)$, and the sum of exposed-case counts has exact conditional moments

$$\mathbb E\Big[\sum_i A_i\Big]=\sum_i e_i,\qquad
\operatorname{Var}\Big(\sum_i A_i\Big)=\operatorname{Var}(U)=\sum_i v_i.$$

These equalities include the case of zero total variance.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Fixed-margin null expectation](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/expected-count.md)
- [Fixed-margin null variance](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/count-variance.md)

## Proof depends on

- [Observed minus expected](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/sub-expected-count.md)
- [Hypergeometric mean](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-mul-hypergeometric-real.md)
- [Hypergeometric variance](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-sq-sub-mean-mul-hypergeometric-real.md)
- [Variance of a finite sum](../../../moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [Shifting the exposed-case count by one](shifting-the-exposed-case-count-by-one.md): the constant test function $1$ centers each $F_i$.
- [Second moment of a single-table contrast](second-moment-of-a-single-table-contrast.md): use $B_iC_i\le T_i^2$ to bound $\mathbb E[F_i^2]$.
- [Monotonicity of expectation](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-le-expect.md): average the pointwise bound on $B_i C_i$.
- [Expectation of a constant on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-const.md): a constant on the finite support has its own value as expectation.
- [Expectation of a finite sum](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-sum.md): take expectations under the joint law of the finite vector of counts.
- [Homogeneity of expectation on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-const-mul.md): pull $1/T_i$ out of each expectation.
- [Change of variables formula for expected values](../../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): work with the finite count laws and their joint law.
- [Variance as the integral of the squared deviation](../../../moments/variances-and-covariances/variance-as-the-integral-of-the-squared-deviation.md): the second moment of a centered contrast equals its variance.
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md): each contrast is a function of its own table.
- [Two members of an independent family of random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md): the independent family is pairwise independent.
- [Variance of a weighted sum of independent shocks](../../../../Economics/general-equilibrium/production-networks/network-origins-of-aggregate-fluctuations/variance-of-a-weighted-sum-of-independent-shocks.md): use weights $1/T_i$ for the contrasts and weights $1$ for the exposed-case counts.
- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md): sum the variance bounds over the strata.
- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): extract the common $\psi\max(1,\psi)$.
- [Variance of an affine image](../../../statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md): under the null $U$ differs from $\sum_i A_i$ by a constant.

## Expansion

Formalize the independent sum and its null specialization without dividing
by the total variance.

## Sources

The linked expectation and variance formulas specify the null centering and scale. The contrast moments and their null specialization are derived here.

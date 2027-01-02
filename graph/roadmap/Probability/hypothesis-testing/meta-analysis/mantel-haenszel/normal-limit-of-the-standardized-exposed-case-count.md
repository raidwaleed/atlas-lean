# Normal limit of the standardized exposed-case count

On a common probability space let row $n\ge1$ consist of $n$ independent
hypergeometric counts $A_i$ with respective population sizes $T_i\ge2$,
marked counts $M_i$ and sample sizes $N_i$, where $0\le M_i,N_i\le T_i$.
All three parameters are integers and may depend on $n$. Suppress the row
index and put

$$
e_i=\frac{N_iM_i}{T_i},\qquad
v_i=\frac{N_i(T_i-N_i)M_i(T_i-M_i)}{T_i^2(T_i-1)},\qquad
V_n=\sum_{i=1}^n v_i.
$$

Suppose $V_n>0$ in every row and $\max_{1\le i\le n}T_i/\sqrt{V_n}\to0$.
Then

$$
\frac{\sum_{i=1}^n(A_i-e_i)}{\sqrt{V_n}}
\ \xrightarrow{\ d\ }\ \mathcal N(0,1).
$$

Individual variances may vanish. No independence between rows is assumed.

## Depends on

- [Hypergeometric distribution](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md)
- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Convergence in distribution](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)

## Proof depends on

- [Mean of the hypergeometric distribution](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-mul-hypergeometric-real.md): the centering constant is $\mathbb E A_i$.
- [Variance of the hypergeometric distribution](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-sq-sub-mean-mul-hypergeometric-real.md): the centered second moment is $v_i$.
- [Change of variables formula for expected values](../../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): compute these moments under each count law.
- [Expectation on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-eq-sum.md): the finite support gives finite second moments.
- [Expectation of a constant plus a function on a finite type](../../../distributions/discrete/expect-const-add.md): subtract $e_i$ from each count.
- [Homogeneity of expectation on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-const-mul.md): scale the centered variables and their squares.
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the positive normalizing factor has square $V_n$.
- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): pull the common factors $1/\sqrt{V_n}$ and $1/V_n$ out of the respective row sums.
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md): centering and scaling preserve independence within a row.
- [Bochner integral under almost everywhere equality](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md): bounds on the support suffice for the truncated moments.
- [Lindeberg condition for a triangular array](../../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-condition-triangular.md): the truncated terms vanish once the largest normalized bound is below the cutoff.
- [Small clusters give the Lindeberg condition](../../../linear-models-multivariate/panel-data-models/generalized-estimating-equations/lindeberg-of-bounded-cluster-growth.md): take $K=1$, $m_{n,i}=T_i$ and $B_n=\sqrt{V_n}$ for counts valued in their finite supports.
- [Lindeberg–Feller central limit theorem](../../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md): the row sums of the normalized second moments equal one.

## Expansion

Formalize the array argument using a single normalization for each row,
including rows with deterministic entries.

## Sources

Derived from the hypergeometric moments and the Lindeberg–Feller theorem.

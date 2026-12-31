# A one-sided empirical divergence below a fixed level has a summable tail

Let $X_1,X_2,\ldots$ be independent random variables on a probability space, with values in $[0,1]$ and common mean $p$. Fix $q$ with $0\le p<q<1$, and for each integer $s\ge1$ let $\widehat p_s=(X_1+\cdots+X_s)/s$. Write $d$ for binary relative entropy in nats and put

$$
d^+(x,q)=\begin{cases}d(x,q)&x<q,\\0&x\ge q.\end{cases}
$$

Let $c$ be a real number with $0\le c<d(p,q)$. Then there is $\delta>0$, depending only on $p$, $q$ and $c$, such that for every integer $s\ge1$

$$
\mathbb P\bigl(d^+(\widehat p_s,q)\le c\bigr)\le e^{-2s\delta^2},
\qquad\text{hence}\qquad
\sum_{s=1}^{\infty}\mathbb P\bigl(d^+(\widehat p_s,q)\le c\bigr)\le\frac{1}{e^{2\delta^2}-1}.
$$

The level $c$ is fixed, so the bound does not depend on where the sum starts or on any horizon.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Binary Relative Entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Convexity of the binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/convexity-of-the-binary-relative-entropy.md)
- [The function $t \mapsto -t \log t$ is continuous](../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/continuity-of-neg-mul-log.md)
- [Lower-tail Hoeffding inequality for averages](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-le-neg-le.md)
- [Tail of a geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Related topics

- [Tail sum for small one-sided empirical KL divergence](one-sided-empirical-kl-tail-sum.md)

## Sources

The lemma is derived here.

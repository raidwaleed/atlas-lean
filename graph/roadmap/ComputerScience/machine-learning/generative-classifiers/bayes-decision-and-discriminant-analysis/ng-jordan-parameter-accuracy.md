# Simultaneous accuracy of the fitted naive Bayes parameters

Let $P$ be a joint law of $(X,Y)$ on $\mathcal X\times\{T,F\}$, with $\mathcal X=\{0,1\}^n$ or $[0,1]^n$ and $n\ge1$, and let $S$ be a sample of $m\ge1$ independent draws from $P$. Take the [naive Bayes parameters](ng-jordan-naive-bayes-parameters.md) of $P$ and their estimates from $S$, with smoothing parameter $\ell\ge0$ for binary inputs and $\ell=0$ for continuous inputs. Let $0<p_0\le\tfrac12$ with $p_0\le\pi_T\le1-p_0$, and let $0<\epsilon_1\le1$ and $0<\delta<1$. If

$$
m\ge\frac{18(1+\ell)}{p_0^2\,\epsilon_1^2}\log\frac{8n}\delta,
$$

then with probability at least $1-\delta$ both labels occur in $S$, and for both labels $b$ and all coordinates $i$

- $|\widehat\pi_b-\pi_b|\le\epsilon_1$;
- $|\widehat q_{ib}-q_{ib}|\le\epsilon_1$ (binary inputs);
- $|\widehat\mu_{ib}-\mu_{ib}|\le\epsilon_1$ and $|\widehat\sigma_i^2-\sigma_i^2|\le\epsilon_1$ (continuous inputs).

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Class sample means](../gaussian-discriminant-analysis/mle-mean.md)
- [Pooled covariance estimate](../gaussian-discriminant-analysis/mle-cov.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

The statement with its constants and its proof are derived here; no further steps need pages.

## Remarks

The source gives a sufficient sample size of order $O(\epsilon_1^{-2}\log(n/\delta))$ for fixed $p_0$ and $\epsilon_1$. It writes $\delta>0$; only the nontrivial range $0<\delta<1$ is stated here.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), PDF p. 4, Lemma 3 and its proof sketch. The explicit constants and the proof are derived here.

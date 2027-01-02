# A logarithmic sample size suffices for naive Bayes

Let $0<p_0\le\tfrac12$, $\ell\ge0$ and $0<\epsilon_0\le1$, and let $F:(0,\infty)\to\mathbb R$ be a function with $F(\tau)\to0$ as $\tau\to0$. Then there is a constant $C$, which depends only on $p_0$, $\ell$, $F$ and $\epsilon_0$, with the following property.

Let $P$ be a joint law of $(X,Y)$ on $\mathcal X\times\{T,F\}$, with $\mathcal X=\{0,1\}^n$ or $[0,1]^n$ and $n\ge1$, and let $S$ be a sample of $m\ge1$ independent draws from $P$. Suppose that $p_0\le\pi_T\le1-p_0$ and either $p_0\le q_{ib}\le1-p_0$ for all $i,b$ (binary inputs) or $\sigma_i^2\ge p_0$ for all $i$ (continuous inputs), and that the [label-dependent mass near the threshold](ng-jordan-margin-mass.md) of $P$ satisfies

$$
G(\tau)\le\frac{\epsilon_0}2+F(\tau)\qquad\text{for all }\tau>0.
$$

Let $0<\delta<1$. If $m\ge C\log(8n/\delta)$, then with probability at least $1-\delta$ the naive Bayes rule $h_{\mathrm{Gen}}$ fitted to $S$, with smoothing parameter $\ell$ for binary inputs and $0$ for continuous inputs, satisfies

$$
\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+\epsilon_0 .
$$

A test pair $(X,Y)$ has law $P$ and is independent of $S$. In $\epsilon(h)=\Pr_P(h(X)\ne Y)$ a rule fitted to $S$ is held fixed, and probabilities of at least $1-\delta$ refer to the draw of $S$ from $P^m$. The rule $h_{\mathrm{Gen},\infty}$ is the naive Bayes rule with the population parameters. If $\tau_0>0$ is such that $F(\tau)\le\epsilon_0/2$ for $0<\tau\le\tau_0$, one can take

$$
C=(1+\ell)\max\Big(\frac{72}{p_0^4},\ \frac{289}{p_0^6\,\tau_0^2}\Big).
$$

The constant is the same for all $n$. So for fixed $\delta$ a sample size of order $\log(8n)$ suffices.

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)
- [Label-dependent mass near the naive Bayes threshold](ng-jordan-margin-mass.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Excess error of the fitted naive Bayes rule through the margin mass](ng-jordan-naive-bayes-excess-error.md)

## Expansion

The statement with its constants and its proof are derived here; no further steps need pages.

## Related results

- [Excess error of empirical risk minimization over affine threshold rules](ng-jordan-empirical-risk-minimizer-excess-error.md): for the discriminative rule a sample size linear in $n$ suffices.
- [Population naive Bayes error is at least the best affine threshold error](ng-jordan-population-errors.md): the two population errors can differ.

## Remarks

The source writes $m=\Omega(\log n)$, read as a sufficient choice and not as a lower bound, for a fixed $\epsilon_0>0$ and a function $F$ independent of $n$.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), PDF p. 5 and the first line of PDF p. 7, Corollary 6. The explicit constants and the proof are derived here.

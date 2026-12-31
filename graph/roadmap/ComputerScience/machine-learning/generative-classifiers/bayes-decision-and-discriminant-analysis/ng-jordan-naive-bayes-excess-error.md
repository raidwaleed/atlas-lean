# Excess error of the fitted naive Bayes rule through the margin mass

Let $P$ be a joint law of $(X,Y)$ on $\mathcal X\times\{T,F\}$, with $\mathcal X=\{0,1\}^n$ or $[0,1]^n$ and $n\ge1$, and let $S$ be a sample of $m\ge1$ independent draws from $P$. Let $0<p_0\le\tfrac12$ be such that $p_0\le\pi_T\le1-p_0$ and either $p_0\le q_{ib}\le1-p_0$ for all $i,b$ (binary inputs) or $\sigma_i^2\ge p_0$ for all $i$ (continuous inputs). Let $h_{\mathrm{Gen},\infty}$ and $h_{\mathrm{Gen}}$ be the naive Bayes rules with the population parameters and with the parameters fitted to $S$, with smoothing parameter $\ell\ge0$ for binary inputs and $\ell=0$ for continuous inputs. A test pair $(X,Y)$ has law $P$ and is independent of $S$. In $\epsilon(h)=\Pr_P(h(X)\ne Y)$ a rule fitted to $S$ is held fixed, and probabilities of at least $1-\delta$ refer to the draw of $S$ from $P^m$. Let $G$ be the [label-dependent mass near the threshold](ng-jordan-margin-mass.md).

1. If the fitted score $\widehat L$ is defined on $\mathcal X$ and $|\widehat L(x)-L_\infty(x)|\le\tau n$ for all $x\in\mathcal X$, then $\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+G(\tau)$.
2. Let $0<\delta<1$ and $u=\log(8n/\delta)$. If $m\ge72(1+\ell)\,u/p_0^4$, then with probability at least $1-\delta$ the fitted score is defined on $\mathcal X$ and

$$
\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+G\Big(\frac{17}{p_0^3}\sqrt{\frac{(1+\ell)\,u}m}\Big).
$$

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)
- [Label-dependent mass near the naive Bayes threshold](ng-jordan-margin-mass.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Simultaneous accuracy of the fitted naive Bayes parameters](ng-jordan-parameter-accuracy.md)
- [Uniform error of the naive Bayes score under small parameter errors](ng-jordan-score-deviation.md)

## Expansion

The statement with its constants and its proof are derived here; no further steps need pages.

## Remarks

The source states the bound as $G\big(O(\sqrt{(\log n)/m})\big)$, with high probability. As $\log n=0$ for $n=1$, the statement here has $\log(8n/\delta)$ instead.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), PDF pp. 4 and 5, Theorem 4, equation (4) and its proof sketch. The explicit constants and the proof are derived here.

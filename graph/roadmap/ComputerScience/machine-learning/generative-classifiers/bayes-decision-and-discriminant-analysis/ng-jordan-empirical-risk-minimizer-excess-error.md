# Excess error of empirical risk minimization over affine threshold rules

Let $P$ be a joint law of $(X,Y)$ on $\mathcal X\times\{T,F\}$, with $\mathcal X=\{0,1\}^n$ or $[0,1]^n$ and $n\ge1$, and let $S$ be a sample of $m\ge1$ independent draws from $P$. Let $\mathcal H$ be the class of the rules on $\mathcal X$ that return $T$ exactly when $\beta^\top x+\theta>0$, for $\beta\in\mathbb R^n$ and $\theta\in\mathbb R$, and let $h_{\mathrm{Dis}}$ be a rule in $\mathcal H$ with the smallest number of errors on $S$. A test pair $(X,Y)$ has law $P$ and is independent of $S$. In $\epsilon(h)=\Pr_P(h(X)\ne Y)$ a rule fitted to $S$ is held fixed, and probabilities of at least $1-\delta$ refer to the draw of $S$ from $P^m$. Write $d=n+1$, and let $0<\delta<1$.

1. If $2m\ge d$, then with probability at least $1-\delta$ every such minimizer satisfies

$$
\epsilon(h_{\mathrm{Dis}})\le\inf_{h\in\mathcal H}\epsilon(h)+\sqrt{\frac{32}{m}\Big(d\log\frac{2em}{d}+\log\frac4\delta\Big)}.
$$

2. Let $0<\epsilon_0\le1$. The square root is at most $\epsilon_0$ if

$$
m\ge\frac{64}{\epsilon_0^2}\Big((n+1)\log\frac{128}{\epsilon_0^2}+\log\frac4\delta\Big).
$$

So for fixed $\epsilon_0$ and $\delta$ a sample size that is linear in $n$ suffices.

## Depends on

- [Generative and discriminative fitting criteria](ng-jordan-fitting-criteria.md)
- [Concept class of affine halfspaces](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality for a countable class on a measurable space](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality-for-a-countable-class.md)
- [VC dimension of affine halfspaces](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class-vc-dim.md)
- [Exponential bound on the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-exp-pow.md)
- [Empirical risk minimization under a uniform deviation bound](../../generalization-bounds-and-concentration/risk-le-add-two-mul-of-forall-abs-sub-le.md)

## Expansion

The statement with its constants and its proof are derived here; no further steps need pages.

## Remarks

The source states the bound as the asymptotic rate $O\big(\sqrt{(n/m)\log(m/n)}\big)$ and the sample size as $m=\Omega(n)$, read as a sufficient choice, for a fixed $\epsilon_0>0$. It writes $\epsilon(h_{\mathrm{Dis},\infty})$ for the infimum. The worst-case linear lower bound that it cites after Proposition 2 is a separate claim and not part of this page.

Of Proposition 2 (PDF p. 3), Lemma 3 (PDF p. 4), Theorem 4 (PDF pp. 4 and 5) and Corollary 6 (PDF p. 5 and the first line of PDF p. 7), only Lemma 3 specifies a confidence level in the source. The rate above is an asymptotic one and not an inequality for all $m$ and $n$: $\log(m/n)$ is nonpositive for $m\le n$.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §3, PDF p. 3, Proposition 2 and the discussion after it. The explicit constants and the proof are derived here.

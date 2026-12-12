# AdaBoost is universally consistent with early stopping

AdaBoost stopped after $\lfloor n^{1-\varepsilon}\rfloor$ rounds is strongly Bayes consistent whenever the base class is closed under sign change, is separable, has finite VC dimension and has a rich enough span.

**Theorem (Bartlett–Traskin).** Let $(X,Y)$ be a random pair in $\mathcal X\times\{-1,1\}$ and let $\mathcal H$ be a class of measurable $\{-1,1\}$-valued base classifiers with finite VC dimension that contains $-h$ for each $h\in\mathcal H$ and is separable in the sense that it has a countable subclass from which every $h\in\mathcal H$ is a pointwise limit of a sequence, and such that the infimum of the exponential risk $\mathbb E\,e^{-YF(X)}$ over the linear span of $\mathcal H$ equals its infimum over all measurable $F$. Let $F_t$ be the AdaBoost combination after $t$ rounds on $n$ i.i.d. copies of $(X,Y)$ (each round adding a base classifier with exact minimization of weighted error); if a round finds a base classifier of weighted error $0$, the procedure stops and returns that classifier. If the number of rounds is $t_n=\lfloor n^{1-\varepsilon}\rfloor$ for some $\varepsilon\in(0,1)$, then

$$
L(\operatorname{sign}F_{t_n})\to L^*\qquad\text{almost surely},
$$

for every distribution of $(X,Y)$ satisfying the span condition.

## Expansion

Control a clipped and stopped version of $F_t$ by uniform convergence over scaled convex hulls of $\mathcal H$. The coefficients are half log-odds of the weighted errors, so they have no finite bound that is independent of $n$ and $t$; this is why the clipped, stopped version is used and not a uniform bound on the $\ell^1$-norm of all coefficients. A crude bound does hold. If $B$ is the sum of the absolute coefficients so far, every example has weight at least $e^{-B}/n$, because the empirical exponential loss never increases. So in a round without a base classifier of weighted error $0$ the error is at least $e^{-B}/n$ and the new coefficient at most $\frac12(\log n+B)$, and after $t$ such rounds the sum is at most $\bigl((3/2)^t-1\bigr)\log n$. This does not replace the clipping. Show that the empirical exponential risk of AdaBoost after $t_n$ rounds approaches the infimum over a slowly growing $\ell^1$-ball, by a numerical convergence analysis of AdaBoost. The samples on which the procedure stops with a base classifier of weighted error $0$ are a separate case: that classifier fits all labels, but its empirical exponential risk is $e^{-1}$ and not the infimum $0$, so the risk bounds above do not cover it. Transfer exponential-risk consistency to 0–1 consistency through classification calibration of the exponential loss.

## Depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Boosting a weak-learning oracle gives PAC learnability](../../generalization-bounds-and-concentration/boosting-a-weak-learning-oracle-gives-pac-learnability.md)
- [AdaBoost minimizes exponential loss whose population minimizer is half the log-odds](exponential-loss-population-minimizer-half-log-odds.md)

## Proof depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Boosting a weak-learning oracle gives PAC learnability](../../generalization-bounds-and-concentration/boosting-a-weak-learning-oracle-gives-pac-learnability.md)
- [AdaBoost minimizes exponential loss whose population minimizer is half the log-odds](exponential-loss-population-minimizer-half-log-odds.md)

## Sources

- P. L. Bartlett and M. Traskin, *AdaBoost is consistent*, Journal of Machine Learning Research 8 (2007), main theorem. [https://jmlr.org/papers/v8/bartlett07b.html](https://jmlr.org/papers/v8/bartlett07b.html)

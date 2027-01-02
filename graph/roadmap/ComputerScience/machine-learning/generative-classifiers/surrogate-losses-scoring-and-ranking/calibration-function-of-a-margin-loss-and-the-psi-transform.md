# The calibration function of a margin loss and the ψ-transform

For binary classification the uniform calibration function of a margin loss has as its biconjugate the ψ-transform of Bartlett, Jordan and McAuliffe.

Let $\varphi\colon\mathbb R\to[0,\infty)$ be Borel, and consider the losses on $\{-1,1\}\times\mathbb R$

$$
L(y,t)=\varphi(yt),\qquad L_{01}(y,t)=\begin{cases}0&\text{if }y=\operatorname{sgn}t,\\1&\text{if }y\ne\operatorname{sgn}t,\end{cases}
$$

where $\operatorname{sgn}t=1$ for $t\ge0$ and $\operatorname{sgn}t=-1$ for $t<0$. For $\eta\in[0,1]$ let $H(\eta)$ and $H^-(\eta)$ be the [optimal conditional risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md) of $\varphi$ and the [optimal conditional risk with the wrong sign](../../supervised-learning/classification-calibrated-losses/wrong-sign-risk.md), and for $\theta\in[0,1]$ let

$$
\tilde\psi(\theta)=H^-\Big(\frac{1+\theta}2\Big)-H\Big(\frac{1+\theta}2\Big).
$$

Let $\psi(\theta)=\sup\{a\theta+b:\ a,b\in\mathbb R,\ av+b\le\tilde\psi(v)\text{ for every }v\in[0,1]\}$ for $\theta\in[0,1]$. Let $\delta$ be the [uniform calibration function](inner-risks-and-calibration-functions.md) of $L$ and $L_{01}$ over the set $\mathcal Q$ of all probability measures on $\{-1,1\}$. Then:

1. $\delta(\varepsilon)=\inf\{\tilde\psi(\theta):\varepsilon\le\theta\le1\}$ for $0\le\varepsilon\le1$, and $\delta(\varepsilon)=\infty$ for $\varepsilon>1$;
2. with $B=1$, the function $\check\delta$ of [Steinwart's inequality](excess-risk-inequality-for-uniformly-calibrated-losses.md) is $\psi$;
3. $L$ is uniformly $L_{01}$-calibrated over $\mathcal Q$ if and only if $\varphi$ is [classification-calibrated](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md).

## Depends on

- [Inner risks, calibration functions and calibrated losses](inner-risks-and-calibration-functions.md)
- [Steinwart's inequality between excess risks for uniformly calibrated losses](excess-risk-inequality-for-uniformly-calibrated-losses.md)
- [Optimal conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [Optimal conditional surrogate risk with the wrong sign](../../supervised-learning/classification-calibrated-losses/wrong-sign-risk.md)
- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)
- [The 0-1 loss](../../supervised-learning/bayes-classifier/zero-one-loss.md)

## Proof depends on

- [Conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Expected 0-1 loss of a fixed prediction](../../supervised-learning/bayes-classifier/lintegral-zero-one-loss.md)
- [Symmetry of the optimal risks](../../supervised-learning/classification-calibrated-losses/opt-risk-one-sub.md)
- [Symmetry of the wrong-sign risks](../../supervised-learning/classification-calibrated-losses/wrong-sign-risk-one-sub.md)
- [A loss is calibrated exactly when its calibration function is positive](calibration-iff-positive-calibration-function.md)
- [Continuity on an open convex domain](../../../../Analysis/convex-analysis-and-variations/convex-functions/continuity-of-convex-functions/continuity-on-an-open-convex-domain.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Expansion

First compare the function $\psi$ with the definition of the ψ-transform in the cited paper. A good expansion computes the excess inner risk of the 0-1 loss, proves the three items in turn, and gives the continuity of $\tilde\psi$ on $(0,1]$, which item 3 uses, a page of its own.

## Related topics

- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)
- [Power bounds for excess classification risk](margin-loss-comparison/power-bounds.md)
- [The psi-transform of a margin loss](margin-loss-comparison/psi-transform.md)

## Sources

- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American Statistical Association 101 (2006) 138–156; numbering of the technical report version <https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf>, Section 2.2 and Definition 2 (Section 2.3), for the optimal conditional risks and the ψ-transform.
- I. Steinwart, *How to compare different loss functions and their risks*, Constructive Approximation 26(2) (2007), Sections 2–3, <https://doi.org/10.1007/s00365-006-0662-3>, for the calibration function.
- The comparison of the two functions and its proof are derived here.

# Steinwart's universal consistency of support vector machines

Soft-margin support vector machines with a universal kernel are universally consistent when the regularization parameter tends to zero slowly enough.

**Theorem (Steinwart).** Let $\mathcal X$ be a compact metric space, $(X,Y)\in\mathcal X\times\{-1,1\}$ with any Borel distribution $P$, and let $k$ be a continuous universal kernel on $\mathcal X$ (its RKHS $H$ is dense in $C(\mathcal X)$). For data $D_n$ of $n$ i.i.d. samples from $P$ and $\lambda>0$ let the pair $(f_{D_n,\lambda},b_{D_n,\lambda})$ be a minimizer, in

$$
(f_{D_n,\lambda},b_{D_n,\lambda})\in\arg\min_{f\in H,\,b\in\mathbb R}\ \lambda\|f\|_H^2+\frac1n\sum_{i=1}^n\big(1-Y_i(f(X_i)+b)\big)_+
$$

(with offset $b$, which need not be unique; the version without offset is analogous). If $\lambda_n\to0$ and $n\lambda_n^2/\log n\to\infty$, then the risk of $\operatorname{sign}(f_{D_n,\lambda_n}+b_{D_n,\lambda_n})$ converges to the Bayes risk $L^*$ in probability, for every $P$ and every choice of the minimizers. The weaker condition $n\lambda_n\to\infty$ in place of $n\lambda_n^2/\log n\to\infty$ is already enough (see the Expansion).

## Remarks

The source's claims beyond the statement above. Call a continuous loss $L:\{-1,1\}\times\mathbb R\to[0,\infty)$ admissible if, for every $p\in[0,1]$ with $p\ne1/2$, all minimizers $t\in[-\infty,\infty]$ of $pL(1,t)+(1-p)L(-1,t)$ have the sign of $2p-1$. This is a condition on the loss alone; it has to hold for every $p$, not only for the conditional probabilities that occur under one distribution $P$. The hinge loss, its square and the squared loss are admissible. Without offset, a convex loss gives universally consistent regularized classifiers if and only if it is admissible, and then every universal kernel and every $\lambda_n$ that tends to zero slowly enough will do. With a free offset the same holds up to technical conditions on the loss. The second source reports these results from the first.

## Expansion

Define universal kernels and the regularized empirical risk minimizer in the RKHS. Show that the approximation error $\inf_{f\in H}(\lambda\|f\|^2+R_\phi(f))-R_\phi^*$ tends to zero by density of $H$ in $C(\mathcal X)$ and Lusin-type approximation of $\eta$-dependent minimizers. Control the estimation error by a concentration inequality for the regularized minimizer, using $\|f_{D,\lambda}\|_H\le\lambda^{-1/2}$, and transfer $\phi$-consistency to 0–1 consistency via classification calibration of the hinge loss.

The condition $n\lambda_n\to\infty$ is enough for the estimation error. Put $\kappa=\sup_x\sqrt{k(x,x)}$. If both labels occur in the sample, every minimizer has $|b|\le1+\kappa\lambda^{-1/2}$: beyond this bound the loss of one label is zero, and moving $b$ towards zero lowers the loss of the other. If only one label occurs, the minimizers are the constants with this sign and absolute value at least $1$, and $b$ can be cut off at the same bound without changing the classification. For all $f+b$ with $\|f\|_H\le\lambda^{-1/2}$ and $b$ in this range, symmetrization and contraction bound the difference between empirical and expected hinge risk by a term of order $(1+\kappa\lambda^{-1/2})/\sqrt n$ in probability. For the problem without offset the [oracle inequality for Soft-SVM](../../supervised-learning/regularized-loss-minimization-and-sgd/soft-svm-oracle-inequality.md) gives such a bound for the expected risk.

Other convex losses are not covered by the theorem (see the Remarks): with a free offset a minimizer need not exist, for example for the logistic loss when all labels in the sample agree.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)
- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)
- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Sources

- I. Steinwart, *Consistency of support vector machines and other regularized kernel classifiers*, IEEE Transactions on Information Theory 51(1) (2005), main consistency theorems. <https://doi.org/10.1109/TIT.2004.839514>
- I. Steinwart, *Sparseness of support vector machines*, Journal of Machine Learning Research 4 (2003), Section 2.1, Definitions 2 and 3 and the report of the consistency results that follows them. <https://jmlr.org/papers/v4/steinwart03a.html>

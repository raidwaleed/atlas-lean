# Steinwart's lower bound on the number of support vectors

In noisy problems the fraction of training points that are support vectors of a consistent SVM tends to at least twice the Bayes risk, so SVM solutions are not sparse.

**Theorem (Steinwart).** Let $\mathcal X$ be a compact metric space, $k$ a continuous universal kernel, and $(X,Y)\in\mathcal X\times\{-1,1\}$ with distribution $P$ such that $P_X$ has no atoms. Let $D_n$ consist of $n$ i.i.d. samples $(X_i,Y_i)$ from $P$, and let $f_{D_n,\lambda_n}=\sum_i\alpha_ik(X_i,\cdot)+b$ be the hinge-loss SVM solution with regularization $\lambda_n$ satisfying the consistency conditions ($\lambda_n\to0$, $n\lambda_n^2/\log n\to\infty$), and let $\#SV(f_{D_n,\lambda_n})=\#\{i:\alpha_i\ne0\}$. Then for every $\varepsilon>0$,

$$
\mathbb P\Big(\frac{\#SV(f_{D_n,\lambda_n})}{n}\ge2L^*-\varepsilon\Big)\to1,
$$

where $L^*$ is the Bayes risk.

For the squared loss the whole noisy region counts. Let $f_n$ be the solution of the same regularized problem with the loss $(1-yt)^2$ in place of the hinge loss, with coefficients $\alpha_i$ as above, and put $\eta(x)=\mathbb P(Y=1\mid X=x)$. Under the same conditions on $\lambda_n$, $\frac1n\sum_{i=1}^n\big(f_n(X_i)-2\eta(X_i)+1\big)^2\to0$ in probability, and so for every $\varepsilon>0$

$$
\mathbb P\Big(\frac{\#SV(f_n)}{n}\ge P_X(0<\eta<1)-\varepsilon\Big)\to1,
$$

because $\alpha_i$ is proportional to the residual $Y_i-f_n(X_i)$, so that a zero coefficient requires a zero residual.

## Remarks

The source's claims beyond the statement above. The first source treats every convex loss $L(y,t)$ with the following property: for every $p\in[0,1]$ with $p\ne1/2$, not only for the values that $\eta$ takes, all minimizers $t\in[-\infty,\infty]$ of $pL(1,t)+(1-p)L(-1,t)$ have the sign of $2p-1$. For each $\varepsilon>0$ the fraction of support vectors is at least $S-\varepsilon$ with probability tending to one, where $S$ is a noise mass determined by the loss: the probability that no finite minimizer of the conditional risk at $X$ gives a zero subgradient of the loss for the observed label $Y$. It is increased by $\frac12P_X(\eta=1/2)$ if, where $\eta=1/2$, each label separately has some minimizer with a zero subgradient of its own loss. This is so for the hinge loss: there the minimizers form the interval $[-1,1]$, and zero is a subgradient at $t=1$ for the label $1$ and at $t=-1$ for the label $-1$, but at no $t$ for both labels. One has $S\ge L^*$, and $S\ge P_X(0<\eta<1)$ if the loss is differentiable (Theorem 9 without offset, Theorem 10 with an offset, a slightly smaller class of losses and nondegenerate $P$; Propositions 11 and 12). The regularization has to tend to zero slowly: for the squared hinge loss and the squared loss, $n\lambda_n^3\to\infty$ without offset and $n\lambda_n^4/\log n\to\infty$ with offset (Examples 3 to 6). For the hinge loss that paper proves the bound $L^*$ and conjectures the factor two of the theorem above (Example 1). The second source announces, for a Gaussian kernel, that the fraction of support vectors tends to $2L^*$ for the hinge loss, to the probability of noise for the squared hinge loss and to $1$ for the squared loss, each under the hypotheses of that paper. For the problem above, which has a free offset, the last limit does not hold without further assumptions: if all labels agree, the solution is the constant function with that label as its value, and all coefficients vanish.

## Expansion

Use the representer form and the KKT conditions: every training point with $Y_if(X_i)<1$ is a support vector with the full coefficient, points with $Y_if(X_i)=1$ may be support vectors with a smaller one, and the coefficients of the two labels balance. Show via consistency that the decision function approximates the Bayes sign away from the points where both labels have conditional probability $1/2$; at such ties there is no Bayes sign to converge to, and they need an argument of their own. Then balance the label masses locally: in a region where one label is the Bayes label, the support vectors carrying the other label have to be balanced by support vectors of the Bayes label, on the margin or inside it, which gives twice the mass of the other label and so $2L^*$ in total. Sign consistency and the points with $Y_if(X_i)<1$ alone do not give this bound. The non-atomic assumption avoids concentration of support vectors at atoms.

For the hinge loss there is also a short way that covers the ties. Let $h_n\in H$ be the solution without its offset, in the RKHS $H$ of $k$, and write $\alpha_i=Y_iv_i/(2n\lambda_n)$. By the stationarity conditions $0\le v_i\le1$, $\sum_iv_iY_i=0$ and

$$
\frac1n\sum_{i=1}^nv_i=\hat R_n+2\lambda_n\|h_n\|_H^2,
$$

where $\hat R_n$ is the empirical hinge risk of the solution. The left side is at most the fraction of support vectors. So this fraction is at least $\hat R_n$, and $\hat R_n\ge2L^*-\varepsilon$ with probability tending to one, because $2L^*$ is the least possible expected hinge risk and the empirical and expected hinge risks differ little, uniformly over the functions that can be solutions (see [Steinwart's universal consistency of support vector machines](universal-consistency-of-support-vector-machines.md)).

For the squared loss, if $\delta\le\eta(X_i)\le1-\delta$, then $|Y_i-2\eta(X_i)+1|\ge2\delta$, so $\alpha_i=0$ forces a summand of at least $4\delta^2$ in the average above; hence the fraction of such points with $\alpha_i=0$ tends to zero in probability. Use the law of large numbers for the points with $\delta\le\eta(X_i)\le1-\delta$ and let $\delta\to0$.

To see that this average tends to zero, write $f_n=h_n+b_n$ with $h_n\in H$ and put $\kappa=\sup_x\sqrt{k(x,x)}$. Comparison with the zero function gives $\|h_n\|_H\le\lambda_n^{-1/2}$, and $b_n$, the mean of the numbers $Y_i-h_n(X_i)$, satisfies $|b_n|\le1+\kappa\lambda_n^{-1/2}$. Over all functions with these two bounds, the empirical and the expected mean of $(Y-f(X))^2$ differ by $O_p(1/(\lambda_n\sqrt n))$, by symmetrization and contraction, and so do those of $(f(X)-2\eta(X)+1)^2$. This tends to zero because $n\lambda_n^2\to\infty$. By the density of $H$ and comparison with fixed functions the expected squared loss of $f_n$ tends to its least value. So the expected value of $(f_n(X)-2\eta(X)+1)^2$ for a new point $X$ tends to zero in probability, and the average over the sample does too.

## Depends on

- [The support vector expansion](../../supervised-learning/logistic-regression-and-support-vector-machines/exists-eq-kernel-expansion-of-is-minimiz.md)

## Proof depends on

- [The support vector expansion](../../supervised-learning/logistic-regression-and-support-vector-machines/exists-eq-kernel-expansion-of-is-minimiz.md)
- [Steinwart's universal consistency of support vector machines](universal-consistency-of-support-vector-machines.md)

## Sources

- I. Steinwart, *Sparseness of support vector machines*, Journal of Machine Learning Research 4 (2003), Theorems 9 and 10, Propositions 11 and 12 and Examples 1 to 6. [https://jmlr.org/papers/v4/steinwart03a.html](https://jmlr.org/papers/v4/steinwart03a.html)
- I. Steinwart, *Sparseness of support vector machines—some asymptotically sharp bounds*, Advances in Neural Information Processing Systems 16 (2003), abstract, for the factor two (the paper itself not read; unverified). [https://papers.neurips.cc/paper_files/paper/2003/hash/4c8c76b39d294759a9000cbda3a6571a-Abstract.html](https://papers.neurips.cc/paper_files/paper/2003/hash/4c8c76b39d294759a9000cbda3a6571a-Abstract.html)

# Asymptotic normality of honest random forests

Random forests of honest, regular, subsampled trees, averaged over all subsamples, give pointwise predictions that are asymptotically Gaussian and centered at the regression function, with a consistent infinitesimal jackknife variance.

**Theorem (Wager–Athey).** Let $(X_i,Y_i)$ be i.i.d. with $X_i\in[0,1]^d$ having a density bounded away from $0$ and $\infty$, $\mu(x)=\mathbb E[Y\mid X=x]$ and $\mu_2(x)=\mathbb E[Y^2\mid X=x]$ Lipschitz, $\operatorname{Var}(Y\mid X=x)>0$, and $\mathbb E[|Y-\mu(x)|^{2+\delta}\mid X=x]\le M$ uniformly for some $\delta,M>0$. Fix $\alpha\in(0,0.2]$, an integer leaf-size parameter $k\ge1$ and $\pi\in(0,1]$, and let $T$ be a tree-growing procedure with axis-aligned splits and tree randomization $\xi$ independent of the data, whose prediction $T(x;\xi,S)$ is the mean of the responses of the estimation points in the leaf of $x$, and that is honest (independently of all data, divide the subsample uniformly at random into splitting and estimation sets of sizes $\lfloor s_n/2\rfloor$ and $\lceil s_n/2\rceil$, and the responses of the estimation points are used only for the leaf means, neither for the splits nor for the choice of the points that are averaged), $\alpha$-regular (each split leaves at least a fraction $\alpha$ of the parent's estimation points on each side, and every leaf contains between $k$ and $2k-1$ estimation points), symmetric in the training indices, and random-split (each coordinate is split with probability at least $\pi/d$ at every node). Let

$$
\hat\mu_n(x)=\binom{n}{s_n}^{-1}\sum_{|S|=s_n}\mathbb E_\xi\,T(x;\xi,S)
$$

be the forest averaging over all subsamples $S$ of size $s_n\asymp n^{\beta}$ and the tree randomization $\xi$ (in practice approximated by sufficiently many Monte Carlo trees). If

$$
\beta_{\min}:=1-\Big(1+\frac{d}{\pi}\cdot\frac{\log(\alpha^{-1})}{\log((1-\alpha)^{-1})}\Big)^{-1}<\beta<1,
$$

then for every fixed $x$ there are $\sigma_n(x)\to0$ with $(\hat\mu_n(x)-\mu(x))/\sigma_n(x)\Rightarrow N(0,1)$, and the infinitesimal jackknife estimate $\hat V_{IJ}(x)$ satisfies $\hat V_{IJ}(x)/\sigma_n^2(x)\to1$ in probability.

**All points for estimation.** The same limits hold for trees in which every point of the subsample is an estimation point, if the splits use only the features of the subsample and randomness that is independent of the data, and no response, and if the other conditions hold with all points as estimation points. To see this, apply the theorem to subsamples of size $2s_n$ and ignore the splitting half. The estimation half is then a uniformly random set of $s_n$ points, so the average over all subsamples is the same as before. In the infinitesimal jackknife the covariance of the tree with the indicator that point $i$ is in the subsample is multiplied by $(n-2s_n)/(n-s_n)$, which tends to $1$.

## Expansion

View the complete forest as a U-statistic of order $s_n$ and apply the Hoeffding (Hájek) projection, showing that the projection's variance dominates via an incrementality lemma that uses honesty and regularity; the projection is for the complete subsample average, and a Monte Carlo forest inherits the result when its Monte Carlo error is negligible. Bound the bias by showing leaves shrink in every coordinate at a polynomial rate, using random-split and $\alpha$-regularity; the condition on $\beta$ makes the bias negligible relative to $\sigma_n$. Apply a Lindeberg CLT to the projection, and prove consistency of the infinitesimal jackknife.

## Depends on

None.

## Proof depends on

- [Hájek projection of a U-statistic](../../../../Probability/nonparametric-survival/u-statistics/hajek-projection.md)

## Sources

- S. Wager and S. Athey, *Estimation and inference of heterogeneous treatment effects using random forests*, Journal of the American Statistical Association 113(523) (2018), main theorems on asymptotic normality and variance estimation (Section 3). <https://doi.org/10.1080/01621459.2017.1319839>

# Step-up rule on ordered local false discovery rates

Let $\ell_1\le\dots\le\ell_m$ be real numbers, the local false discovery rates of $m\ge0$ features in increasing order, and let $\alpha\ge0$. The step-up rule rejects the first $\hat k$ features, where

$$\hat k=\max\Bigl\{i\in\{1,\dots,m\}:\ \frac1i\sum_{j=1}^i\ell_j\le\alpha\Bigr\},$$

and $\hat k=0$ if there is no such $i$. For $\lambda\in\mathbb R$ let $R_\lambda=\{j:\ell_j\le\lambda\}$ be the threshold set of $\lambda$, and let

$$\widehat{\mathrm{FDR}}(\lambda)=\frac{\sum_{j\in R_\lambda}\ell_j}{\max(|R_\lambda|,1)}$$

be its estimated false discovery rate. Then:

1. if $\widehat{\mathrm{FDR}}(\lambda)\le\alpha$, then $|R_\lambda|\le\hat k$;
2. if $\hat k\ge1$ and $\ell_{\hat k}<\ell_j$ for every $j>\hat k$, then $R_\lambda=\{1,\dots,\hat k\}$ for $\lambda=\ell_{\hat k}$.

See [Covariate-assisted local FDR for replicability](covariate-assisted-replicability-lfdr.md) for one kind of local false discovery rate.

## Remarks

Suppose that $1\le\hat k<m$ and $\ell_{\hat k}<\ell_{\hat k+1}$. By the two items, the thresholds $\lambda\ge\ell_{\hat k}$ with $\widehat{\mathrm{FDR}}(\lambda)\le\alpha$ are those with $\lambda<\ell_{\hat k+1}$. So the supremum of all thresholds with $\widehat{\mathrm{FDR}}(\lambda)\le\alpha$ is $\ell_{\hat k+1}$, and it is not attained. This is not part of the formal statement.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: optimal FDR control procedure, <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

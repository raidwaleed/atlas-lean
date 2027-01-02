# Cauchy combination of independent auxiliary p-values into one covariate

Let $n\ge1$, let $p_1,\dots,p_n$ be independent random variables with the uniform law on $(0,1)$, and let $w_1,\dots,w_n\ge0$ be numbers with $\sum_kw_k=1$. Put

$$T=\sum_{k=1}^nw_k\tan\bigl((\tfrac12-p_k)\pi\bigr),\qquad x=\tfrac12-\frac{\arctan(T)}{\pi}.$$

Then $T$ has the standard Cauchy law, and $x$ has the uniform law on $(0,1)$.

## Depends on

None.

## Proof depends on

- [Characteristic function of a sum of independent random variables](../../../../Probability/characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)

## Expansion

Each $\tan((\tfrac12-p_k)\pi)$ is a standard Cauchy variable, with characteristic function $s\mapsto e^{-|s|}$. By independence $T$ has the characteristic function $s\mapsto\prod_ke^{-w_k|s|}=e^{-|s|}$. The distribution function of the standard Cauchy law is $t\mapsto\tfrac12+\arctan(t)/\pi$, which is continuous and strictly increasing, so its value at $T$, which is $1-x$, is uniform on $(0,1)$.

The combined $x$ can serve as the covariate of the [covariate-assisted local FDR for replicability](covariate-assisted-replicability-lfdr.md) when several auxiliary p-values are available for one feature. For dependent p-values the law of $T$ need not be the standard Cauchy law, which is then used as an approximation.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: combination of multiple auxiliary covariates, <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

# Dependence of the covariate-assisted local FDR on the covariate

Let the weights $\xi_{klr}$, $(k,l,r)\in\{0,1\}^3$, be nonnegative with

$$\xi_{kl1}\,\xi_{110}\le\xi_{kl0}\,\xi_{111}\qquad\text{for every }(k,l)\in\{0,1\}^2\setminus\{(1,1)\}.$$

Let $f_{11},f_{21},f_{31}:\mathbb R\to\mathbb R$ be functions, $f_{31}$ positive and non-increasing on $(0,1)$, and let $p_1$ and $p_2$ be real numbers with $f_{11}(p_1)\ge0$ and $f_{21}(p_2)\ge0$. Then the [covariate-assisted local FDR](covariate-assisted-replicability-lfdr.md) $\mathrm{Lfdr}(p_1,p_2,x)$ with these weights and functions is a non-decreasing function of $x\in(0,1)$, for the fixed $p_1$ and $p_2$.

See [Example of a smaller covariate-assisted local FDR at a larger covariate](smaller-covariate-assisted-lfdr-at-a-larger-covariate.md) for weights that violate the displayed condition.

## Remarks

If all weights are positive, the condition says that the odds $\xi_{kl1}/\xi_{kl0}$ of an auxiliary signal in the primary states $(k,l)$ are at most the odds $\xi_{111}/\xi_{110}$ in the state $(1,1)$. The source states monotonicity in all three arguments without this restriction. This is not part of the formal statement.

The following formula needs neither the displayed condition on the weights nor a positive or non-increasing $f_{31}$. Let the weights, $f_{11}(p_1)$, $f_{21}(p_2)$ and $t=f_{31}(x)$ be nonnegative with $f_{11}(p_1)f_{21}(p_2)(\xi_{110}+\xi_{111}t)>0$. Then the odds $\mathrm{Lfdr}/(1-\mathrm{Lfdr})$ are the sum over $(k,l)\ne(1,1)$ of

$$\frac{f_{1k}(p_1)f_{2l}(p_2)}{f_{11}(p_1)f_{21}(p_2)}\cdot\frac{\xi_{kl0}+\xi_{kl1}t}{\xi_{110}+\xi_{111}t} .$$

For each pair $(k,l)$ the second factor is a non-increasing function of $t$ on the set of all $t\ge0$ with $\xi_{110}+\xi_{111}t>0$ exactly when $\xi_{kl1}\,\xi_{110}\le\xi_{kl0}\,\xi_{111}$. This is not part of the formal statement.

## Proof sketch

With $t=f_{31}(x)>0$ one has

$$\mathrm{Lfdr}=\frac{\alpha+\beta t}{(\alpha+\beta t)+(\gamma+\delta t)},$$

where $\alpha$ and $\beta$ are the sums of $\xi_{kl0}f_{1k}(p_1)f_{2l}(p_2)$ and of $\xi_{kl1}f_{1k}(p_1)f_{2l}(p_2)$ over $(k,l)\ne(1,1)$, and $\gamma=\xi_{110}f_{11}(p_1)f_{21}(p_2)$, $\delta=\xi_{111}f_{11}(p_1)f_{21}(p_2)$. All four are nonnegative. If the denominator vanishes for one $t>0$, all four are $0$, and the value is $0$ for every $t>0$. The condition on the weights gives $\beta\gamma\le\alpha\delta$. For $0<t'\le t$, the numerator at $t'$ times the denominator at $t$, minus the numerator at $t$ times the denominator at $t'$, is $(\alpha\delta-\beta\gamma)(t-t')\ge0$, so the ratio is non-increasing in $t$. Since $t$ is non-increasing in $x$, the claim follows.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: oracle procedure (Equations (1)–(2)), <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

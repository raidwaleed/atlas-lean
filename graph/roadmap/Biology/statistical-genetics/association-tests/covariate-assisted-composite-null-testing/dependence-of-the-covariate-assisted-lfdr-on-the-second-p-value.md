# Dependence of the covariate-assisted local FDR on the second primary p-value

Let the weights $\xi_{klr}$, $(k,l,r)\in\{0,1\}^3$, be nonnegative, let $f_{11},f_{21},f_{31}:\mathbb R\to\mathbb R$ be functions, $f_{21}$ positive and non-increasing on $(0,1)$, and let $p_1$ and $x$ be real numbers with $f_{11}(p_1)\ge0$ and $f_{31}(x)\ge0$. Then the [covariate-assisted local FDR](covariate-assisted-replicability-lfdr.md) $\mathrm{Lfdr}(p_1,p_2,x)$ with these weights and functions is a non-decreasing function of $p_2\in(0,1)$, for the fixed $p_1$ and $x$.

## Proof sketch

For fixed $p_1$ and $x$ there are numbers $a,b,c\ge0$, independent of $p_2$, such that $\mathrm{Lfdr}=(a+bt)/(a+(b+c)t)$ with $t=f_{21}(p_2)>0$: the states with $l=0$ contribute $a$, the states $(0,1,0)$ and $(0,1,1)$ contribute $bt$, and the states $(1,1,0)$ and $(1,1,1)$ contribute $ct$ to the denominator. If the denominator vanishes for one $t>0$, then $a=b+c=0$, and the value is $0$ for every $t>0$. Otherwise, for $0<t'\le t$,

$$(a+bt')(a+(b+c)t)-(a+bt)(a+(b+c)t')=ac\,(t-t')\ge0,$$

so the ratio is non-increasing in $t$. Since $t$ is non-increasing in $p_2$, the claim follows.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: oracle procedure (Equations (1)–(2)), <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

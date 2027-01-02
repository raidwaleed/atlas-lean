# Covariate-assisted local FDR for replicability

Let $\xi_{klr}$, for $(k,l,r)\in S=\{0,1\}^3$, be real numbers, let $f_{11},f_{21},f_{31}:\mathbb R\to\mathbb R$ be functions, and let $f_{10}=f_{20}=f_{30}=1$ be the constant function. Put $\mathcal H=S\setminus\{(1,1,0),(1,1,1)\}$; this set of the $(k,l,r)$ with $(k,l)\ne(1,1)$ is called the composite null. For real numbers $p_1,p_2,x$ the covariate-assisted local false discovery rate is

$$\mathrm{Lfdr}(p_1,p_2,x)=\begin{cases}\dfrac{\sum_{(k,l,r)\in\mathcal H}\xi_{klr}f_{1k}(p_1)f_{2l}(p_2)f_{3r}(x)}{\sum_{(k,l,r)\in S}\xi_{klr}f_{1k}(p_1)f_{2l}(p_2)f_{3r}(x)}&\text{if the denominator is not }0,\\[2ex]0&\text{otherwise.}\end{cases}$$

See [Covariate-assisted local FDR as a posterior probability](covariate-assisted-lfdr-as-a-posterior-probability.md) for its probabilistic meaning, [Covariate-dependent weights of the four-group replicability mixture](covariate-dependent-weights-of-the-four-group-mixture.md) for a second formula, and [Step-up rule on ordered local false discovery rates](step-up-rule-on-ordered-local-false-discovery-rates.md) for a rejection rule. See [Dependence of the covariate-assisted local FDR on the first primary p-value](dependence-of-the-covariate-assisted-lfdr-on-the-first-p-value.md), [Dependence of the covariate-assisted local FDR on the second primary p-value](dependence-of-the-covariate-assisted-lfdr-on-the-second-p-value.md) and [Dependence of the covariate-assisted local FDR on the covariate](dependence-of-the-covariate-assisted-lfdr-on-the-covariate.md) for monotonicity.

## Remarks

**Model.** For features $i=1,\dots,m$ one observes p-values $p_{1i},p_{2i}\in(0,1)$ from two primary studies and an auxiliary covariate $x_i\in(0,1)$, a p-value from a related study. Hidden states $\theta_{1i},\theta_{2i},\zeta_i\in\{0,1\}$ mark non-null effects, and the joint state $s_i=(\theta_{1i},\theta_{2i},\zeta_i)$ equals $(k,l,r)$ with probability $\xi_{klr}$. Given the states, the three p-values are independent with densities $f_{1k}$, $f_{2l}$ and $f_{3r}$ on $(0,1)$, the constant $1$ being the uniform density. The auxiliary state may disagree with the primary states. The local FDR of feature $i$ is $\mathrm{Lfdr}_i=\mathrm{Lfdr}(p_{1i},p_{2i},x_i)$.

**Composite null.** The set $\mathcal H$ corresponds to the null hypothesis $H_{0i}:\ s_i\in\mathcal H$ that feature $i$ is not non-null in both primary studies.

**Densities that can vanish.** The monotonicity comparisons of the three pages on dependence linked above also hold for nonnegative, non-increasing densities that can vanish, provided the mixture density, the denominator of $\mathrm{Lfdr}$, is positive at both points compared. Keep the same weight condition for the covariate: $\xi_{kl1}\,\xi_{110}\le\xi_{kl0}\,\xi_{111}$ for every $(k,l)\ne(1,1)$. Indeed, for nonnegative weights and fixed values of the other two arguments, the ratio is $(a+bt)/(a+c+(b+d)t)$, where $t$ is the varying density value and $a,b,c,d\ge0$ do not depend on it. At $0\le t'\le t$ the difference of the cross-products, $(a+bt')(a+c+(b+d)t)-(a+bt)(a+c+(b+d)t')$, is $(ad-bc)(t-t')$. For a primary p-value $c=0$; for the covariate the weight condition gives $ad\ge bc$. This includes, for example, $\xi_{000}>0$ and $f_{11}(u)=2\cdot\mathbf 1_{(0,1/2)}(u)$. No comparison with a zero denominator is asserted.

This is not part of the definition.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: oracle procedure (Equations (1)–(2)), motivation to incorporate auxiliary information (Equation (3) and the derivation of $\eta_{kl}$), optimal FDR control procedure, and combination of multiple auxiliary covariates, <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

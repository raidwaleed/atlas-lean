# Covariate-assisted local FDR as a posterior probability

Let $\xi_s\ge0$, $s\in S=\{0,1\}^3$, be weights with $\sum_s\xi_s=1$, let $f_{11},f_{21},f_{31}:\mathbb R\to\mathbb R$ be measurable and positive on $(0,1)$, and let $f_{10}=f_{20}=f_{30}=1$. For each $s=(k,l,r)$ let $\kappa_s$ be the measure on $\mathbb R^3$ with density $f_{1k}(p_1)f_{2l}(p_2)f_{3r}(x)$ on $(0,1)^3$ and $0$ elsewhere, and suppose that these eight measures are finite.

Let $\rho$ be the measure on $S\times\mathbb R^3$ with $\rho(\{s\}\times E)=\xi_s\,\kappa_s(E)$, let $\nu=\sum_s\xi_s\kappa_s$ be its marginal on $\mathbb R^3$, and for $y\in\mathbb R^3$ let $P(\cdot\mid y)$ be the posterior law of the state, that is, the family of probability measures on $S$ that depends measurably on $y$ and satisfies $\rho(A\times E)=\int_EP(A\mid y)\,\nu(dy)$ for all $A\subseteq S$ and all Borel sets $E$.

Then, for $\nu$-almost every $y=(p_1,p_2,x)$, with the [covariate-assisted local FDR](covariate-assisted-replicability-lfdr.md) $\mathrm{Lfdr}$ for these weights and functions,

$$P\bigl(\{(k,l,r):(k,l)\ne(1,1)\}\mid y\bigr)=\mathrm{Lfdr}(p_1,p_2,x),\qquad P\bigl(\{(1,1,0),(1,1,1)\}\mid y\bigr)=1-\mathrm{Lfdr}(p_1,p_2,x).$$

## Remarks

The posterior law is determined up to a $\nu$-null set of $y$. This is not part of the formal statement.

When $f_{11}$, $f_{21}$ and $f_{31}$ integrate to $1$ on $(0,1)$, each $\kappa_s$ is a probability measure under which the three coordinates are independent. If the state $(\theta_1,\theta_2,\zeta)$ has law $\xi$ and the p-values $(p_1,p_2,x)$ have law $\kappa_s$ given the state $s$, the first identity reads $\mathrm{Lfdr}(p_1,p_2,x)=1-P(\theta_1=\theta_2=1\mid p_1,p_2,x)$ almost surely. This is not part of the formal statement.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: oracle procedure (Equations (1)–(2)), <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

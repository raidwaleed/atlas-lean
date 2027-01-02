# Covariate-dependent weights of the four-group replicability mixture

Let $\xi_{klr}$, $(k,l,r)\in\{0,1\}^3$, be real numbers, let $f_{11},f_{21},f_{31}:\mathbb R\to\mathbb R$ be functions, and let $f_{10}=f_{20}=f_{30}=1$. For $x\in\mathbb R$ put

$$m(x)=\sum_{k,l,r}\xi_{klr}f_{3r}(x),\qquad \eta_{kl}(x)=\frac{\xi_{kl0}+\xi_{kl1}f_{31}(x)}{m(x)}\quad(k,l\in\{0,1\}).$$

Quotients with denominator $0$ are read as $0$. Then, for all real $p_1,p_2,x$,

$$\frac{\sum_{k,l,r}\xi_{klr}f_{1k}(p_1)f_{2l}(p_2)f_{3r}(x)}{m(x)}=\sum_{k,l}\eta_{kl}(x)\,f_{1k}(p_1)\,f_{2l}(p_2).$$

If moreover $m(x)\ne0$, then the [covariate-assisted local FDR](covariate-assisted-replicability-lfdr.md) is

$$\mathrm{Lfdr}(p_1,p_2,x)=\frac{\sum_{(k,l)\ne(1,1)}\eta_{kl}(x)\,f_{1k}(p_1)\,f_{2l}(p_2)}{\sum_{k,l}\eta_{kl}(x)\,f_{1k}(p_1)\,f_{2l}(p_2)}.$$

## Remarks

Suppose that $\xi$ is a probability on the states, that $f_{11},f_{21},f_{31}$ are probability densities on $(0,1)$, and that the p-values $p_1$, $p_2$ and the covariate $x$ are independent given the state, with densities $f_{1k},f_{2l},f_{3r}$ in the state $(k,l,r)$. Then $m$ is the density of the covariate on $(0,1)$, and for $x\in(0,1)$ with $m(x)>0$ the first identity gives the conditional density of $(p_1,p_2)$ given $x$, for $p_1,p_2\in(0,1)$:

$$f(p_1,p_2\mid x)=\eta_{00}(x)+\eta_{01}(x)f_{21}(p_2)+\eta_{10}(x)f_{11}(p_1)+\eta_{11}(x)f_{11}(p_1)f_{21}(p_2).$$

Here $\eta_{kl}(x)$ is the conditional probability of the primary states $(k,l)$ given $x$. If $f_{31}=1$ on $(0,1)$, the weights $\eta_{kl}(x)=\xi_{kl0}+\xi_{kl1}$ do not depend on $x\in(0,1)$. In general the weights vary with the covariate. Suppose that the pairs of states and covariate of different features are independent. Then, given all covariates, the primary states of feature $i$ have the law $(\eta_{kl}(x_i))_{k,l}$, and so the primary states of features with different weights are not exchangeable given the covariates. This is not part of the formal statement.

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: motivation to incorporate auxiliary information (Equation (3) and the derivation of $\eta_{kl}$), <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.

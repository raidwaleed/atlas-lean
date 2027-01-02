# Mediated expression score regression (MESC)

Fix a SNP $k$ and genes $i=1,\dots,G$. On a probability space let the random variables $\beta_{ik}$ (the effect of SNP $k$ on the expression of gene $i$), $\alpha_i$ (the effect of the expression of gene $i$ on the trait) and $\gamma_k$ (the effect of SNP $k$ on the trait that is not mediated by expression) be given, and let

$$\omega_k=\sum_{i=1}^{G}\beta_{ik}\alpha_i+\gamma_k$$

be the total effect of SNP $k$ on the trait. Suppose that $\alpha_i$, $\gamma_k$ and the products $\beta_{ik}\alpha_i$ are square integrable; for $\alpha_i$ and $\gamma_k$ it is enough that they are equal almost surely to measurable functions. Write $\beta_{\cdot k}=(\beta_{1k},\dots,\beta_{Gk})$, and suppose that there are real numbers $\mathbb E[\alpha^2]$ and $\mathbb E[\gamma^2]$ such that, almost surely, for all genes $i$ and $i'$,

$$\mathbb E[\alpha_i\alpha_{i'}\mid\beta_{\cdot k}]=0\ (i\ne i'),\quad\mathbb E[\alpha_i\gamma_k\mid\beta_{\cdot k}]=0,\quad\mathbb E[\alpha_i^2\mid\beta_{\cdot k}]=\mathbb E[\alpha^2],$$

and suppose that $\mathbb E[\gamma_k^2\mid\beta_{\cdot k}]=\mathbb E[\gamma^2]$ almost surely.

Then, almost surely,

$$\mathbb E\!\left[\omega_k^2\,\middle|\,\beta_{\cdot k}\right]=\mathbb E[\alpha^2]\sum_{i=1}^{G}\beta_{ik}^2+\mathbb E[\gamma^2].$$

See [Expression-mediated heritability](expression-mediated-heritability.md) for the model of all SNPs, and [Heritability estimates from the expression score regression](heritability-estimates-from-the-expression-score-regression.md) for estimates of its two heritability components.

## Remarks

The number $\sum_i\beta_{ik}^2$ is called the expression score of SNP $k$: by the identity, the conditional mean of $\omega_k^2$ is an affine function of it, with slope $\mathbb E[\alpha^2]$ and intercept $\mathbb E[\gamma^2]$. The identity has the form of an LD-score regression in which the total squared cis-eQTL effect of a SNP takes the place of the LD score.

Zero covariance of squared effects does not imply a constant conditional second moment. For one gene let $B=\beta_{1k}^2$ be uniform on $\{0,1,2\}$ and let $U$ be an independent random sign. Take $\alpha_1=U\,\mathbf 1_{\{B=1\}}$. Then $\mathbb E[B\alpha_1^2]=1/3=\mathbb E[B]\,\mathbb E[\alpha_1^2]$, but $\mathbb E[\alpha_1^2\mid\beta_{1k}]=\mathbf 1_{\{B=1\}}$. The same example with $\gamma_k$ in place of $\alpha_1$ applies to non-mediated effects.

If the condition on $\mathbb E[\alpha_i^2\mid\beta_{\cdot k}]$ fails, the slope can be biased in the direction of the relation between the squares of the eQTL effect and of the gene effect. Precisely, let $G=1$ and $B=\beta_{1k}^2$, let all other hypotheses hold, and let $\mathbb E[\alpha_1^2\mid\beta_{1k}]=g(B)$ for a nondecreasing function $g$ on $[0,\infty)$, where $B$ and $g(B)B$ are square integrable and $\operatorname{Var}(B)>0$. Then the slope of the affine function of $B$ that is closest to $\mathbb E[\omega_k^2\mid\beta_{1k}]$ in mean square is at least $\mathbb E[\alpha_1^2]$; if $g$ is nonincreasing, it is at most $\mathbb E[\alpha_1^2]$.

The two conditions on second moments are conditional forms of gene–eQTL and of pleiotropy–eQTL independence. They do not imply the conditions on the cross moments. For example, let $G=2$, $\beta_{1k}=\beta_{2k}=1$, $\alpha_1=\alpha_2=U$ for a centred random sign $U$, and $\gamma_k=0$. Then $\mathbb E[\omega_k^2\mid\beta_{\cdot k}]=4\operatorname{Var}(U)$, whereas the right side of the identity is $2\operatorname{Var}(U)$.

Suppose that, instead of one common value, $\mathbb E[\alpha_i^2\mid\beta_{\cdot k}]=\tau_d$ almost surely for all genes $i$ in the category $d$ of a finite partition of the genes, the other hypotheses being unchanged. Then $\mathbb E[\omega_k^2\mid\beta_{\cdot k}]=\sum_d\tau_d\sum_{i\in d}\beta_{ik}^2+\mathbb E[\gamma^2]$ almost surely, with one slope for each category (stratified MESC).

This is not part of the formal statement.

If all hypotheses hold except $\mathbb E[\gamma_k^2\mid\beta_{\cdot k}]=\mathbb E[\gamma^2]$, the slope is biased in the direction of the correlation between the expression score and the squared non-mediated effect. Precisely, let $S=\sum_i\beta_{ik}^2$ and $\gamma_k^2$ be square integrable with $\operatorname{Var}(S)>0$, and let $b$ be the slope of the affine function of $S$ that is closest to $\mathbb E[\omega_k^2\mid\beta_{\cdot k}]$ in mean square. Then

$$b=\mathbb E[\alpha^2]+\frac{\operatorname{Cov}(\gamma_k^2,S)}{\operatorname{Var}(S)}.$$

This is not part of the formal statement.

## Proof sketch

Squaring $\omega_k$ gives $\sum_{i,i'}\beta_{ik}\beta_{i'k}\alpha_i\alpha_{i'}+2\sum_i\beta_{ik}\alpha_i\gamma_k+\gamma_k^2$. Taking the expectation given $\beta_{\cdot k}$, the conditional zero cross moments remove the terms $i\ne i'$ and the $\alpha\gamma$ terms, leaving $\sum_i\beta_{ik}^2\,\mathbb E[\alpha_i^2\mid\beta_{\cdot k}]+\mathbb E[\gamma_k^2\mid\beta_{\cdot k}]$, and the constant conditional second moments turn these into $\mathbb E[\alpha^2]$ and $\mathbb E[\gamma^2]$.

## Sources

- D. W. Yao, L. J. O'Connor, A. L. Price et al., "Quantifying genetic effects on disease mediated by assayed gene expression levels", Nature Genetics (2020), Methods ("Definition of $h^2_{\mathrm{med}}$", "Unstratified MESC" with Equations 1–2, "Model assumptions", "Stratified MESC"), <https://doi.org/10.1038/s41588-020-0625-2> (PMC7276299).

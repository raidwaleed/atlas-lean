# Heritability estimates from the expression score regression

Let $M$ SNPs and $G$ genes be given, with real numbers $\omega_1,\dots,\omega_M$, the total effects of the SNPs on a trait, and expression scores $s_k=\sum_{i=1}^G\beta_{ik}^2$, where $\beta_{ik}$ is the effect of SNP $k$ on the expression of gene $i$. Suppose that $s_1,\dots,s_M$ are not all equal, and let $\hat a$ and $\hat c$ be the slope and the intercept of the least-squares line of $\omega_k^2$ on $s_k$, that is, the unique minimizer of

$$(a,c)\mapsto\sum_{k=1}^M\bigl(\omega_k^2-a\,s_k-c\bigr)^2 .$$

Let $\hat h_{\mathrm{cis}}$ be a real number, an estimate of the average cis-heritability of the expression of the $G$ genes. The estimates of the mediated and of the non-mediated heritability are

$$\hat h^2_{\mathrm{med}}=G\,\hat a\,\hat h_{\mathrm{cis}},\qquad\hat h^2_{\mathrm{nonmed}}=M\,\hat c.$$

## Depends on

- [Mediated expression score regression (MESC)](mediated-expression-score-regression.md): under the hypotheses stated there, the conditional mean of $\omega_k^2$ is affine in $s_k$, with slope $\mathbb E[\alpha^2]$ and intercept $\mathbb E[\gamma^2]$.
- [Expression-mediated heritability](expression-mediated-heritability.md): under the hypotheses stated there, the two components are $G\,\mathbb E[\alpha^2]\,\mathbb E[h^2_{\mathrm{cis}}]$ and $M\,\mathbb E[\gamma^2]$.

## Proof depends on

None.

## Expansion

For summary statistics under linkage disequilibrium the regression takes another form. Suppose that, conditionally on the expression scores $s_k$, the hypotheses of the [stratified LD-score regression](../../stratified-ld-score-regression/integral-chi-sq-of-annot.md) hold, those on the noise included, and that the effect of each SNP $k$ has the second moment $a s_k+c$, with the same $a$ and $c$ for all SNPs. Then, conditionally on the scores, the mean association statistic of SNP $j$ is an affine function of the weighted expression score $\sum_kr_{jk}^2s_k$ and of the LD score $\sum_kr_{jk}^2$, where $r_{jk}$ is the correlation of the SNPs $j$ and $k$. With one second-moment coefficient for each category of genes there is one weighted score for each category.

## Sources

- D. W. Yao, L. J. O'Connor, A. L. Price et al., "Quantifying genetic effects on disease mediated by assayed gene expression levels", Nature Genetics (2020), Methods ("Unstratified MESC" with Equations 1–2 and "Stratified MESC"), <https://doi.org/10.1038/s41588-020-0625-2> (PMC7276299).

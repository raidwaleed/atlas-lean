# Feature-type-penalized graphical lasso

Sparse Gaussian graphical models of gene expression whose nodes are both total expression levels and relative isoform abundances. After normalization, let $S$ be the sample covariance matrix of the [total expression](total-expression.md) (TE) of the genes and the [isoform ratios](isoform-ratio.md) (IR) of their isoforms, without the [least abundant isoform](is-least-abundant-choice.md) of each gene. The *transcriptome-wide network* is the support of the [estimated precision matrix](is-estimate.md) $\hat\Theta$ for $S$ and the [feature-type penalty matrix](penalty-matrix.md): an edge joins features $r\ne c$ when $\hat\Theta_{rc}\ne0$.

TE–TE edges indicate co-regulated transcription, TE–IR edges indicate a gene whose expression level is associated with another gene's splicing (for example a splicing factor and its target), and IR–IR edges indicate co-regulated splicing.

The objective is the negative Gaussian log-likelihood of a precision matrix plus a weighted lasso penalty; a zero entry of $\Theta$ means conditional independence of the two features given all others in a Gaussian model, so edges are partial rather than marginal correlations. Using isoform ratios instead of isoform-level expression matters because transcriptional regulation changes all isoform levels of a gene together, while splicing regulation changes their proportions; a network on isoform expression levels would confound the two mechanisms. Separate penalties let the densities of the three edge classes be tuned independently despite their very different numbers of candidate pairs. Saha et al. leave the diagonal unpenalized ($\lambda_d = 0$), use a small penalty $\lambda_s = 0.05$ between features of the same gene, choose $\lambda_{tt}, \lambda_{ti}, \lambda_{ii}$ to give a scale-free topology, and fit per-tissue networks for 16 GTEx tissues with a scalable graphical lasso solver; network hubs were strongly enriched for splicing and RNA-binding genes.

## Total expression and isoform ratios

- [Total expression of a gene](total-expression.md)
- [Isoform ratio](isoform-ratio.md)
- [The isoform ratios of an expressed gene sum to one](sum-isoform-ratio.md)
- [A dropped ratio is determined by the others](isoform-ratio-eq-one-sub.md)
- [The kept ratios satisfy no nontrivial affine relation](eq-zero-of-forall-sum-mul-isoform-ratio.md)
- [Choice of least abundant isoforms](is-least-abundant-choice.md)
- [Least abundant isoforms can be chosen](exists-is-least-abundant-choice.md)
- [Feature types](feature-type.md)
- [Network features](feature.md)
- [Gene of a feature](gene.md)
- [Type of a feature](type.md)
- [Association types](association-type.md)
- [Association type of a pair of feature types](association-type-2.md)
- [Feature values](feature-value.md)
- [Abundances from total expression and ratios](eq-mul-total-expression.md)

## The feature-type penalty matrix

- [The five penalties of the feature-type penalty matrix](penalties.md)
- [Penalty between features of distinct genes](cross.md)
- [Nonnegative penalties](nonneg.md)
- [Absolute values of the penalties](abs.md)
- [The cross-gene penalty is symmetric in the types](cross-comm.md)
- [Absolute value of a cross-gene penalty](abs-cross.md)
- [Nonnegative cross-gene penalties](cross-nonneg.md)
- [Nonzero cross-gene penalties](cross-ne-zero.md)
- [Absolute penalties are nonnegative](abs-nonneg.md)
- [Nonnegative penalties are their own absolute values](abs-eq-self.md)
- [The feature-type penalty matrix](penalty-matrix.md)
- [Diagonal penalty](penalty-matrix-apply-self.md)
- [Same-gene penalty](penalty-matrix-apply-of-ne-of-gene-eq.md)
- [Cross-gene penalty by feature types](penalty-matrix-apply-of-gene-ne.md)
- [The penalty matrix is symmetric](penalty-matrix-is-symm.md)
- [Nonnegative penalty matrix](penalty-matrix-nonneg.md)
- [Absolute value of the penalty matrix](abs-penalty-matrix.md)
- [Nonzero off-diagonal penalties](penalty-matrix-ne-zero.md)

## The estimate

- [The objective of Equation (1)](objective.md)
- [The feature-type-penalized precision estimate](is-estimate.md)
- [The objective through the Gaussian log-likelihood](objective-eq.md)
- [Equation (1) is a weighted graphical lasso](is-estimate-iff.md)
- [Uniqueness of the estimate](unique.md)
- [The entrywise absolute penalty matrix](of-abs-penalty-matrix.md)
- [Existence and uniqueness, unpenalized diagonal allowed](exists-unique-is-estimate.md)
- [Existence and uniqueness with a penalized diagonal](exists-unique-is-estimate-of-diag-ne-zer.md)
- [Without penalties a singular `S` has no estimate](not-is-estimate-zero-of-det-eq-zero.md)
- [Existence for sample covariances](exists-unique-is-estimate-sample-cov.md)
- [No unpenalized estimate for fewer samples than features](not-is-estimate-zero-sample-cov.md)

## Optimality conditions and the network

- [Optimality conditions](is-estimate-iff-exists-subgradient.md)
- [The diagonal of the covariance estimate](inv-apply-self.md)
- [An unpenalized diagonal keeps the variances](inv-apply-self-of-diag-eq-zero.md)
- [A precision matrix vanishes off its network](is-supported-on-markov-graph.md)
- [Entrywise bound at the estimate](abs-inv-sub-le.md)
- [Edges sit on the boundary](abs-inv-sub-eq-of-adj.md)
- [Screening](not-adj-of-abs-inv-sub-lt.md)

## Partial correlations and conditional independence

- [Partial correlation from the precision matrix](partial-corr.md)
- [Vanishing partial correlations](partial-corr-eq-zero-iff.md)
- [Edges are nonzero partial correlations](markov-graph-adj-iff-partial-corr-ne-zer.md)
- [Partial correlations lie in `(-1, 1)`](abs-partial-corr-lt-one.md)
- [Partial correlation in the Gaussian model with precision `Θ`](partial-correlation-submatrix-inv.md)
- [Conditional independence in the Gaussian model](cond-indep-fun-iff-not-adj.md)

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz, et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, <https://doi.org/10.1101/gr.216721.116> (PMC5668942), Methods "Per-tissue Transcriptome-Wide Networks", Equations (1)–(2).
- J. Friedman, T. Hastie, R. Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441, <https://doi.org/10.1093/biostatistics/kxm045>.

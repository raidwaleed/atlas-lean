# Block form of a quadratic matrix product with a covariate block and one SNP

Let $Z\in\mathbb R^{n\times q}$ and $s\in\mathbb R^n$, and let $X=[Z,s]\in\mathbb R^{n\times(q+1)}$ be the matrix whose columns are those of $Z$ followed by $s$. For every symmetric $A\in\mathbb R^{n\times n}$,

$$X^\top AX=\begin{pmatrix}Z^\top AZ&Z^\top As\\(Z^\top As)^\top&s^\top As\end{pmatrix},$$

where $Z^\top As$ is a column with $q$ entries and $s^\top As$ is a $1\times1$ block.

See [Population-aware permutations in linear mixed models](population-aware-permutations-in-linear-mixed-models.md) for permuted fixed-effects matrices.

## Remarks

In an association scan the columns of $Z$ are the intercept and the covariates, which are the same for all SNPs, and $s$ is the genotype vector of the SNP under test. For a fixed permutation matrix $P_\tau$ and a fixed $A$, applying the identity to $P_\tau^\top X=[P_\tau^\top Z,P_\tau^\top s]$ shows that the block $(P_\tau^\top Z)^\top A(P_\tau^\top Z)$ has to be computed only once for the permutation, and that the other blocks depend on the SNP. This is not part of the formal statement.

## Sources

- John M, Korte A, Todesco M, Grimm DG. Population-aware permutation-based significance thresholds for genome-wide association studies. *Bioinformatics Advances* 4(1):vbae168 (2024), Section 2, Lemma 2. <https://doi.org/10.1093/bioadv/vbae168>. PMCID: PMC11639184.

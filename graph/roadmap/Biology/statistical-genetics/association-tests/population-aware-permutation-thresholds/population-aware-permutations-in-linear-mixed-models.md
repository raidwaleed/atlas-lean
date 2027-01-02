# Population-aware permutations in linear mixed models

Let $(K,\sigma_g^2,\sigma_e^2)$ be the [variance components](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/model.md) of a linear mixed model on $n$ individuals: $K$ is a positive semidefinite real $n\times n$ matrix, $\sigma_g^2\ge0$ and $\sigma_e^2>0$. Put $V=\sigma_g^2K+\sigma_e^2I$. Let $X\in\mathbb R^{n\times p}$ be a fixed-effects matrix and $y\in\mathbb R^n$ a vector of phenotypes. Let $\tau$ be a permutation of $\{1,\dots,n\}$ with permutation matrix $P_\tau$, so that $(P_\tau y)_i=y_{\tau(i)}$, and put $V'=P_\tau VP_\tau^\top$. Then permuting $y$ and $V$ by $\tau$ has the same effect as permuting the rows of $X$, and of a SNP vector, by $\tau^{-1}$ and keeping $y$ and $V$, in the following sense.

1. The [log-likelihoods](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/log-lik.md) coincide: $\log N(P_\tau y\mid X\beta,V')=\log N(y\mid P_\tau^\top X\beta,V)$ for every $\beta\in\mathbb R^p$, where $N(\cdot\mid\mu,W)$ is the density of the normal law with mean $\mu$ and covariance $W$.
2. The [generalized least-squares estimators](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/gls.md) coincide: $\hat\beta(X,P_\tau y,V')=\hat\beta(P_\tau^\top X,y,V)$, where $\hat\beta(X,y,V)=(X^\top V^{-1}X)^{-1}X^\top V^{-1}y$.
3. For every $x\in\mathbb R^n$ and every $\gamma\in\mathbb R$ the [profile log-likelihoods](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/profile-log-lik.md) of the effect $\gamma$ of the SNP $x$ coincide: $\sup_\beta\log N(P_\tau y\mid X\beta+\gamma x,V')=\sup_\beta\log N(y\mid P_\tau^\top X\beta+\gamma P_\tau^\top x,V)$, with $\beta$ running over $\mathbb R^p$.
4. For every $x\in\mathbb R^n$ the [score statistics](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/score-stat.md) coincide: $T(X,x,P_\tau y,V')=T(P_\tau^\top X,P_\tau^\top x,y,V)$, where $T(X,x,y,V)=(x^\top Qy)^2/(x^\top Qx)$ and $Q=V^{-1}-V^{-1}X(X^\top V^{-1}X)^{-1}X^\top V^{-1}$.

In items 2 and 4 the inverse of a singular matrix is read as $0$, and $T$ is $0$ when its denominator is $0$; no condition on the rank of $X$ is needed.

See [Block form of a quadratic matrix product with a covariate block and one SNP](block-form-for-a-covariate-block-and-one-snp.md) for a matrix identity that concerns the case $X=[Z,s]$.

## Remarks

The matrix $V'$ is the covariance of the linear mixed model with $P_\tau KP_\tau^\top$ in place of $K$ and the same variances. In the model $y=X\beta+u+\epsilon$ with independent $u\sim N(0,\sigma_g^2K)$ and $\epsilon\sim N(0,\sigma_e^2I)$, the genetic effect $u$ contributes the part $\sigma_g^2K$ of $V$. Permuting $y$ alone in general pairs the phenotypes with the wrong rows of $V$ as well as with the wrong genotypes. Permuting $y$ together with $V$ keeps their alignment and can change only the alignment with the rows of the fixed-effects matrix, and by the theorem this population-aware permutation can be carried out by permuting the rows of the fixed-effects matrix of each SNP. This is not part of the formal statement.

When the same variance components serve for all markers, the covariate block of the linked block form is reused across markers, but in general not across permutations: for a fixed eigenbasis of $K$ the design in this basis in general changes with the permutation, and if the variance components are refitted for each permutation, their ratio can change as well. John et al. report that the reuse made population-aware permutations nearly as fast as permuting phenotypes alone. In their simulations with skewed phenotypes the population-aware thresholds were slightly stricter, with lower phenotype-wise false discovery rates than the phenotype-only, Bonferroni and Benjamini–Hochberg comparisons. These are study observations, not consequences of the permutation identity. This is not part of the formal statement.

The theorem also holds for $\sigma_e^2=0$ when $\sigma_g^2>0$ and $K$ is positive definite, so that $V$ is positive definite too. This is not part of the formal statement.

## Proof sketch

From $P_\tau^\top P_\tau=I$ one gets $V'^{-1}=P_\tau V^{-1}P_\tau^\top$ and $\det V'=\det V$. The quadratic form satisfies $(P_\tau y-X\beta)^\top V'^{-1}(P_\tau y-X\beta)=(y-P_\tau^\top X\beta)^\top V^{-1}(y-P_\tau^\top X\beta)$, which gives items 1 and 3. Items 2 and 4 follow by inserting $V'^{-1}$ into the formulas.

## Sources

- John M, Korte A, Todesco M, Grimm DG. Population-aware permutation-based significance thresholds for genome-wide association studies. *Bioinformatics Advances* 4(1):vbae168 (2024), Section 2, Eq. 1, Lemma 1 and Lemma 2. <https://doi.org/10.1093/bioadv/vbae168>. PMCID: PMC11639184.

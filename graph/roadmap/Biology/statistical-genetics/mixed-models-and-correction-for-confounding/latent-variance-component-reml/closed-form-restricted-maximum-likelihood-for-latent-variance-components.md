# Closed-form restricted maximum likelihood for latent variance components

**Model.** Expression of $m$ genes in $n$ samples is $Y\in\mathbb{R}^{n\times m}$ with columns $y_i$ (independent, with population mean zero). Empirically subtracting each column mean would make $Y^\top\mathbf 1=0$, incompatible with the positive definiteness assumed below. Known confounders form $Z\in\mathbb{R}^{n\times d}$ and $p$ latent variables form $X\in\mathbb{R}^{n\times p}$. For each gene,

$$y_i=Zv_i+Xw_i+\epsilon_i,\qquad \begin{bmatrix}v_i\\w_i\end{bmatrix}\sim\mathcal{N}\Big(0,\begin{bmatrix}B&D\\D^\top&A\end{bmatrix}\Big),\quad \epsilon_i\sim\mathcal{N}(0,\sigma^2I),$$

with noise independent of the random effects and $A=\mathrm{diag}(\alpha_1^2,\dots,\alpha_p^2)$, so $y_i\sim\mathcal{N}(0,K)$ with $K=ZBZ^\top+ZDX^\top+XD^\top Z^\top+XAX^\top+\sigma^2I$. Let $C=\frac1mYY^\top$ be the sample covariance; throughout, $C$ is assumed positive definite, which holds exactly when $Y$ has rank $n$ (so $m\ge n$; the source takes $m>n$). The negative log-likelihood is (up to constants) $\log\det K+\mathrm{tr}(K^{-1}C)$. Assume $Z$ has full column rank $d<n$ and, when latent variables are present, $1\le p<n-d$. Write the SVD $Z=(U_1\ U_2)\binom{\Gamma_1}{0}V^\top$, $C_{11}=U_1^\top CU_1$, $C_{12}=U_1^\top CU_2$, $C_{22}=U_2^\top CU_2$ with eigenvalues $\lambda_1\ge\dots\ge\lambda_{n-d}$ and eigenvectors $w_1,\dots,w_{n-d}$, and $W_p=(w_1,\dots,w_p)$.

**Statements.**
1. *(Latent factors only.)* Without known covariates and with $\lambda_p>\lambda_j$ for some $j>p$, one maximum-likelihood solution of $K=XAX^\top+\sigma^2I$ has $\hat x_j=u_j$ (eigenvectors of $C$), $\hat\alpha_j^2=\lambda_j-\hat\sigma^2$ and $\hat\sigma^2=\frac{1}{n-p}\sum_{j>p}\lambda_j$ (probabilistic PCA).
2. *(Known covariates only.)* If $\lambda_{\min}(C_{11})>\mathrm{tr}(C_{22})/(n-d)$, the ML solution of $K=ZBZ^\top+\sigma^2I$ with $B\succeq0$ is $\hat B=V\Gamma_1^{-1}(C_{11}-\hat\sigma^2I)\Gamma_1^{-1}V^\top$, $\hat\sigma^2=\mathrm{tr}(C_{22})/(n-d)$.
3. *(Full model, restricted ML.)* Over latent variables orthogonal to the known ones ($X^\top Z=0$) and diagonal $A\succeq0$, if $\lambda_p>\lambda_j$ for some $j>p$, one choice of restricted ML estimates is

$$\hat X=U_2W_p,\qquad \hat A=\mathrm{diag}(\lambda_1-\hat\sigma^2,\dots,\lambda_p-\hat\sigma^2),\qquad \hat\sigma^2=\frac{1}{n-d-p}\sum_{j=p+1}^{n-d}\lambda_j,$$

and, if $\lambda_{\min}(C_{11})>\hat\sigma^2$, the candidate estimates for the remaining covariance blocks are $\hat B=V\Gamma_1^{-1}(C_{11}-\hat\sigma^2I)\Gamma_1^{-1}V^\top$, $\hat D=V\Gamma_1^{-1}C_{12}W_p$. These give a feasible maximizer at the displayed latent fit if and only if the joint random-effect covariance is positive semidefinite, equivalently

$$\hat B-\hat D\hat A^{-1}\hat D^\top\succeq0.$$

The eigenvalue condition makes $\hat B$ positive definite but does not imply this last inequality.
4. *(Characterization.)* Among matrices with $p$ orthonormal columns orthogonal to $Z$, $\hat X$ minimizes the mean residual variance $\sigma^2(X)=(\mathrm{tr}(C_{22})-\mathrm{tr}(X^\top CX))/(n-d-p)$; equivalently, the latent factors explain the most variance not already explained by the known confounders.

## Depends on

- [Covariance of the mixed-model response](../../../quantitative-genetics/linear-mixed-models-and-blup/covariance-mixed-model-response.md)

## Expansion

Rotating samples by $(U_1\ U_2)$ splits the problem into a covariate block and its orthogonal complement. Restricted to the complement (the REML part, free of the fixed covariate directions), the covariance is $U_2^\top XAX^\top U_2+\sigma^2I$, which is the probabilistic PCA problem for $C_{22}$, solved by its top eigenvectors with the noise variance equal to the average discarded eigenvalue.

For the remaining fit, rotate the complement further into the retained and discarded eigenvectors. The discarded coordinates have covariance $\hat\sigma^2 I$ and zero model cross covariance with the rest, so their contribution to the likelihood is constant. On the retained and covariate coordinates, the displayed estimates match the entire sample covariance block, including $C_{12}W_p$. This minimizes the negative log-likelihood there: for sample block $S$ and model block $H$, the excess over $H=S$ is the sum of $t-1-\log t\geq0$ over the eigenvalues of $H^{-1/2}SH^{-1/2}$. The fit is admissible only if the Schur complement above is positive semidefinite, since $\hat A$ is positive definite.

For example, take $n=3$, $d=p=1$, $Z=e_1$ and

$$C=\begin{pmatrix}2&3/2&0\\3/2&2&0\\0&0&1\end{pmatrix}.$$

Its eigenvalues are $7/2,1,1/2$. With $U_2=(e_2,e_3)$ the discarded variance is $1$, below $C_{11}=2$. Yet $\hat A=\hat B=1$ and $\hat D=3/2$ give Schur complement $-5/4$, so this candidate cannot be used.

Finally, $\mathrm{tr}(X^\top CX)$ is a weighted sum of the eigenvalues of $C_{22}$ with weights equal to the squared projection lengths of the corresponding unit eigenvectors onto the chosen subspace. The weights lie in $[0,1]$ and sum to $p$, so the top $p$ eigenvectors maximize this trace and minimize the mean residual variance.

## Sources

- Muhammad Ammar Malik and Tom Michoel, "Restricted maximum-likelihood method for learning latent variance components in gene expression data with known and unknown confounders", G3 (Bethesda) 12 (2022), jkab410, <https://doi.org/10.1093/g3journal/jkab410>. Numbering follows the arXiv version, arXiv:2005.02921 (2020): model (Methods), Theorems 1–5 and Propositions 1–2, <https://doi.org/10.48550/arXiv.2005.02921>.

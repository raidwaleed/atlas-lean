# Dudbridge's variance explained by a cross-trait polygenic score

**Model.** Let $m \geq 1$ be the number of markers and $n_1 \geq 1$ the size of a training sample. For each marker $i = 1, \dots, m$, let $\beta_{i1}$ and $\beta_{i2}$ be its random effects on a first and on a second trait, and let $\hat\beta_{i1} = \beta_{i1} + \epsilon_{i1}$ be the estimate of $\beta_{i1}$ from the training sample, with estimation error $\epsilon_{i1}$. All these variables are square-integrable, and there are real numbers $\sigma_1^2$ and $\sigma_{12}$ such that, for all $i$ and $j$,

- $\mathbb E[\beta_{i1}\beta_{j1}] = \sigma_1^2$ if $i = j$ and $0$ otherwise;
- $\mathbb E[\epsilon_{i1}\epsilon_{j1}] = 1/n_1$ if $i = j$ and $0$ otherwise;
- $\mathbb E[\beta_{i1}\epsilon_{j1}] = 0$;
- $\mathbb E[\beta_{i1}\beta_{i2}] = \sigma_{12}$ and $\mathbb E[\epsilon_{i1}\beta_{i2}] = 0$;
- $\mathbb E[\hat\beta_{i1}] = 0$.

If all the effects and errors have mean $0$, then $\sigma_1^2$ and $1/n_1$ are the variances of the effects $\beta_{i1}$ and of the errors $\epsilon_{i1}$, and $\sigma_{12}$ is the covariance of the two effects of a marker.

An individual of an independent target sample has marker genotypes $G_1, \dots, G_m$ and an error $E_2$. These are square-integrable random variables, the vector $(G_1, \dots, G_m, E_2)$ is independent of all the effects and estimation errors, and $\mathbb E[G_i G_j] = 1$ if $i = j$ and $0$ otherwise, as for standardized uncorrelated markers. The second trait and the polygenic score of this individual are

$$Y_2 = \sum_{i=1}^m \beta_{i2} G_i + E_2, \qquad \hat S = \sum_{i=1}^m \hat\beta_{i1} G_i .$$

For square-integrable $S$ and $Y$ write $R^2_{S,Y} = \operatorname{Cov}(S,Y)^2 / (\operatorname{Var}(S)\operatorname{Var}(Y))$, read as $0$ if the denominator is $0$. The same convention applies to every quotient below with denominator $0$.

**Statement.**

1. The moments and the proportion of the variance of $Y_2$ explained by the score are

    $$\operatorname{Var}(\hat S) = m\Bigl(\sigma_1^2 + \frac1{n_1}\Bigr), \qquad \operatorname{Cov}(\hat S, Y_2) = m\,\sigma_{12}, \qquad R^2_{\hat S, Y_2} = \frac{m\,\sigma_{12}^2}{\bigl(\sigma_1^2 + \frac1{n_1}\bigr)\operatorname{Var}(Y_2)} .$$

2. Suppose that $\sigma_{12} = \sigma_1^2$ and $\operatorname{Var}(Y_2) = 1$, as for the same standardized trait in both samples, and put $\sigma_g^2 = m\sigma_1^2$. Then

    $$R^2_{\hat S, Y_2} = \frac{\sigma_g^4}{\sigma_g^2 + m/n_1} = \sigma_g^2 \cdot \frac{n_1 \sigma_g^2}{n_1 \sigma_g^2 + m} .$$

    Moreover, $R^2_{\hat S, Y_2}$ is $\sigma_g^2$ times the [squared accuracy](accuracy-sq.md) of the score in the [effect-estimate model](prsmodel.md) of the first trait.
3. Let $A \neq 0$ be a real number and replace every estimate $\hat\beta_{i1}$ in the score by $A\hat\beta_{i1}$. Then $R^2_{\hat S, Y_2}$ does not change. If $R^2_{\hat S, Y_2} < 1$, then for every integer $n_2 \geq 0$ and every $\alpha \in (0,1)$ neither does the value of

    $$1 - \Phi\bigl(\Phi^{-1}(1 - \tfrac{\alpha}{2}) - \sqrt\lambda\bigr) + \Phi\bigl(\Phi^{-1}(\tfrac{\alpha}{2}) - \sqrt\lambda\bigr), \qquad \lambda = \frac{n_2\, R^2_{\hat S, Y_2}}{1 - R^2_{\hat S, Y_2}},$$

    where $\Phi$ is the standard normal distribution function. Here $n_2$ stands for the size of the target sample.
4. For a marker $i$ and a real number $A$ let $M(A) = \mathbb E[(A\hat\beta_{i1} - \beta_{i1})^2]$. Then

    $$M(A) - M(1) = (A - 1)\Bigl[(A + 1)\Bigl(\sigma_1^2 + \frac1{n_1}\Bigr) - 2\sigma_1^2\Bigr],$$

    and $M(A) < M(1)$ holds if and only if

    $$\frac{\sigma_1^2 - 1/n_1}{\sigma_1^2 + 1/n_1} < A < 1 .$$

    The function $M$ is smallest at $A^* = \sigma_1^2/(\sigma_1^2 + 1/n_1)$, where $M(A^*) = \dfrac{\sigma_1^2/n_1}{\sigma_1^2 + 1/n_1}$. For $A = 2$ the error grows: $M(2) - M(1) = \sigma_1^2 + 3/n_1$.

See [Daetwyler–Dudbridge formula](accuracy-sq-eq-of-s2.md) for the squared accuracy in item 2.

## Remarks

The declaration also takes, in item 3, every real $\alpha$ and the case $R^2_{\hat S, Y_2} = 1$, with $\Phi^{-1}(u)$ read as $0$ for $u$ outside $(0,1)$ and $\lambda$ as $0$ for $R^2_{\hat S, Y_2} = 1$.

The conditions $\mathbb E[\beta_{i1}\beta_{j1}] = 0$, $\mathbb E[\epsilon_{i1}\epsilon_{j1}] = 0$ and $\mathbb E[\beta_{i1}\epsilon_{j1}] = 0$ for $i \neq j$ are not needed in items 1, 3 and 4 and for the two formulas for $R^2_{\hat S, Y_2}$ in item 2, since in the moments of the score the terms with two different markers vanish by $\mathbb E[G_i G_j] = 0$. For effects and errors with mean $0$, $R^2_{\hat S, Y_2}$ in item 2 is also in this case $\sigma_g^2$ times the squared correlation of $\hat S$ with the genetic value $\sum_i \beta_{i1}G_i$. When $(G_1, \dots, G_m)$ is independent of the effects and estimation errors, it is enough that $E_2$ is independent of the genotypes and of the estimation errors and uncorrelated with $\hat S$, since $E_2$ enters only through $\operatorname{Cov}(\hat S, E_2)$ and $\operatorname{Var}(Y_2)$.

The source's claims beyond the statement above. In the model of the source the first trait is $Y_1 = \sum_{i=1}^{m}\beta_{i1}G_i + E_1$, with an error $E_1$ independent of $G$, and one assumes in addition that $\operatorname{Var}\beta_{i2} = \sigma_2^2$ for every marker. The condition $\mathbb{E}[\hat\beta_{i1}] = 0$ is the one under which the source states its moment formulas (its Eq. 7, "if $\mathbb{E}[\hat\beta] = 0$"). In item 2, for effects and errors with mean $0$, $R^2_{\hat S, Y_2}$ is the [Daetwyler–Dudbridge accuracy](accuracy-sq-eq-of-s2.md) multiplied by $\sigma_g^2$, since the score predicts the phenotype rather than the genetic value.

Shrinking all estimates by a common factor $A > 0$, as in the normal-prior posterior mean $A\hat\beta_{i1}$ with $A = \sigma_1^2/(\sigma_1^2 + n_1^{-1})$, leaves $R^2_{\hat S, Y_2}$ (and the power of the association test of the score) unchanged, since a two-sided test of the correlation depends on the score only through the size of its correlation with $Y_2$. For the posterior mean the effect and the error are independent normal variables with mean $0$, and $\sigma_1^2 > 0$.

The paper extends these moments to scores restricted to markers with $P$-values in a window, using truncated-normal moments of $\hat\beta_{i1}$, and to binary traits through the liability-threshold model.

## Proof sketch

(outline; not compared with the source's proof)

Since $\mathbb E[G_iG_j] = 0$ for $i \neq j$ and $\mathbb E[G_i^2] = 1$, and the $G_i$ are independent of the effects and estimates, $\mathbb{E}[\hat S^2] = \sum_i\mathbb{E}[\hat\beta_{i1}^2] = m(\sigma_1^2 + n_1^{-1})$ and $\mathbb{E}[\hat S\,Y_2] = \sum_i\mathbb{E}[\hat\beta_{i1}\beta_{i2}] = m\sigma_{12}$. A correlation is invariant under positive rescaling of either variable, and its square under rescaling by any factor that is not $0$, which gives the first claim of item 3.

## Sources

- F. Dudbridge, "Power and predictive accuracy of polygenic risk scores", PLoS Genetics 9 (2013), e1003348, Methods, "Quantitative model" and "Shrinkage estimation", <https://doi.org/10.1371/journal.pgen.1003348> (PMC3605113).

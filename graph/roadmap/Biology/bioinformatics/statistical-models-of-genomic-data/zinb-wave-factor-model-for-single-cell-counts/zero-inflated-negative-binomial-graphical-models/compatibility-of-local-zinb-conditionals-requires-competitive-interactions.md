# Compatible zero-inflated negative binomial conditionals and their log-mean slopes

**Model.** Fix two distinct count coordinates in a conditioning set, and fix the values of the other coordinates in the set. Write $x,y\in\{0,1,\ldots\}$ for the two counts. With positive finite inverse dispersion $\theta$ and mean $m>0$, write

$$
B_{\theta,m}(x)=\frac{\Gamma(\theta+x)}{\Gamma(\theta)\,x!}\left(\frac{\theta}{\theta+m}\right)^\theta\left(\frac{m}{\theta+m}\right)^x.
$$

Take conditional mass functions

$$
f_1(x\mid y)=\pi(y)\mathbf 1_{x=0}+(1-\pi(y))B_{\theta,\exp(\nu+\beta y)}(x),
$$

$$
f_2(y\mid x)=\rho(x)\mathbf 1_{y=0}+(1-\rho(x))B_{\phi,\exp(\eta+\delta x)}(y),
$$

where $\theta,\phi>0$ are fixed real numbers, $\nu,\eta,\beta,\delta$ are real and $\pi(y),\rho(x)\in[0,1)$. The probabilities of extra zeros need not have a particular link function.

**Theorem.** Suppose a real table $P$ and strictly positive weights $w,v$ satisfy, for every pair of counts,

$$
P(x,y)=w(y) f_1(x\mid y)=v(x) f_2(y\mid x).
$$

Then $\beta=\delta=0$. No normalization of the weights is needed.

For a joint law on a finite collection of counts with the specified conditionals, take the conditional joint table of the pair given any configuration of the other conditioning coordinates of positive probability. Its marginal weights are positive because each conditional mass function is positive at every count. In a log-linear mean model the fixed coordinates enter the intercepts; the theorem applies to each pair of coordinates used in the two regressions. The fixed sizes may differ between coordinates.

**Regression convention.** For example, $X_{is}$ may denote the UMI count for gene $s\in V=\{1,\ldots,p\}$ in cell $i$. For $s\in K\subseteq V$, the conditional law given the other counts in $K$ is the mixture of an atom at zero of weight $\pi_{is\mid K}$ and the negative binomial law of mean $\mu_{is\mid K}$ and inverse dispersion $\theta_s$ with weight $1-\pi_{is\mid K}$. The log and logit model uses

$$
\log\mu_{is\mid K}=\nu^\mu_{s\mid K}+\sum_{t\in K\setminus\{s\}}\beta^\mu_{st\mid K}x_{it},\qquad
\operatorname{logit}(1-\pi_{is\mid K})=\nu^\pi_{s\mid K}+\sum_{t\in K\setminus\{s\}}\beta^\pi_{st\mid K}x_{it}.
$$

In the coefficient convention an edge $s-t$ is absent when, and only when, both coefficients in each direction vanish for all $K$ containing the pair. Without extra zeros the model reduces to negative binomial conditionals; with the means fixed these tend to Poisson conditionals as the sizes tend to infinity. The finite-size conclusion excludes even strictly negative log-mean slopes, not just positive ones. For general probabilities of extra zeros it does not rule out dependence through them: a product of two negative binomial laws with additional mass at $(0,0)$ has conditionals of the form in the theorem. With the logit link it does: comparing the two factorizations at $(0,y)$ for $y\ge1$ shows that $\pi(y)/(1-\pi(y))$ is constant there, so the coefficient of $y$ in the logit vanishes too.

## Proof sketch

For $x>0$, the first factorization gives $\log P(x,y)=C(x)+D(y)+x g(y)$, where $g(y)=\log(m_y/(\theta+m_y))$ and $m_y=\exp(\nu+\beta y)$. For $y>0$ the other factorization gives the same form with the roles reversed. Thus $\log P(2,y)-\log P(1,y)$ is affine in $y$ for positive counts. Hence $g(1)+g(3)=2g(2)$. With $t=\exp(\beta)$, exponentiating and clearing positive factors gives $\theta\exp(\nu)t(t-1)^2=0$, so $\beta=0$. Interchanging the coordinates gives $\delta=0$.

Equivalently, the log ratio at $x$ and $1$ cancels the extra-zero weight for positive $x$. Its mixed difference between $y$ and $1$ is $(x-1)(g(y)-g(1))$. Exchanging variables and setting $x=2$ forces $g$ to be affine on the positive integers. For $\beta\ne 0$, strict convexity of $y\mapsto\log(\theta+\exp(\nu+\beta y))$ contradicts this.

For positive full conditionals, ratios along changes of one coordinate determine a compatible joint mass up to a constant; the resulting kernel must be summable. In Besag's auto-Poisson model with no extra zeros, symmetric nonpositive pair coefficients suffice: the interaction factor is at most one on nonnegative counts. A positive pair coefficient instead gives divergent mass along the diagonal of that pair with all other counts zero. This summability argument does not replace the finite-size compatibility test.

## Remarks

These remarks are not part of the theorem. Theorem 1 of Nguyen and coauthors states an equivalence with negative coefficients, and the proof follows Besag's analysis of auto-models. That a joint law allows no positive mean coefficients is the analogue for these counts of Besag's restriction for auto-Poisson models. Strict negativity cannot be necessary: independent counts with constant means and constant extra-zero probabilities have zero slopes. Nor do symmetric negative log-mean slopes suffice at finite sizes, by the theorem above.

Section 4 uses neighbourhood selection with PC-stable rather than a joint likelihood, in a setting allowing positive associations. The source discusses the product of conditionals as a pseudo-likelihood and tests $H_0:\beta^\mu_{st\mid K}=\beta^\pi_{st\mid K}=0$ with the deviance $2(\hat\ell_s-\hat\ell_s^0)$, using an asymptotic $\chi^2_2$ reference under regularity conditions.

## Sources

- T. K. H. Nguyen, K. Van den Berge, M. Chiogna and D. Risso, *Structure learning for zero-inflated counts, with an application to single-cell RNA sequencing data*, arXiv:2011.12044 (2020), Section 3 (model specification, Theorem 1) and Section 4 (structure learning), <https://doi.org/10.48550/arXiv.2011.12044>.

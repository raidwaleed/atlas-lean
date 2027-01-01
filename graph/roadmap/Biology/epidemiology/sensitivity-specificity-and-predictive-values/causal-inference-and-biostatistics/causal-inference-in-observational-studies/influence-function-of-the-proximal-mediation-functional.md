# A mean-zero expression for the proximal mediation functional

**Setting.** Observed data are $(X, Z, A, M, W, Y)$: baseline covariates $X$, a binary exposure $A \in \{0,1\}$, a mediator $M$ with values in a countable set $\mathcal S$, an outcome $Y$, and two proxies $Z$ (exposure-inducing) and $W$ (outcome-inducing) of an unmeasured confounder $U$. Write $M(a)$ and $Y(a,m)$ for potential outcomes. The target is $\psi = E[Y\{1, M(0)\}]$. This is the setting of the [proximal mediation formula for a discrete mediator](proximal-mediation-formula-2.md).

**Measurability and integrability.** The sample space and the value spaces are nonempty standard Borel spaces, and the points of $\mathcal S$ are measurable. All variables and bridge functions are measurable, and so is $(m,\omega) \mapsto Y(a,m)(\omega)$ jointly for each $a$. $Y\{1,M(0)\}$ and $h_0(W,X)$ are integrable. For the outcome bridges below, $Y$ is square-integrable in arm $A=1$, $h_1(W,M,X)$ is square-integrable in arm $A=1$, and, where the second of their equations is used, $h_1(W,M,X)$ and $h_0(W,X)$ are square-integrable in arm $A=0$. The products in the representations below are integrable. A condition on a bridge function is imposed when that bridge function is used.

**Assumptions.**

1. *Consistency:* $M(a) = M$ when $A = a$, and $Y(a,m) = Y$ when $A = a, M = m$.
2. *Positivity:* $\Pr(M = m \mid A,U,X) > 0$ for all $m \in \mathcal S$, and $0 < \Pr(A = 1 \mid U, X) < 1$, almost surely.
3. *Latent exchangeability:* $Y(a,m) \perp A \mid U,X$; $Y(a,m) \perp M(a) \mid A = a, U, X$; $M(a) \perp A \mid U, X$.
4. *Latent cross-world independence:* $Y(a,m) \perp M(a^*) \mid U, X$ for all $a, a^*$ and $m$.
5. *Proxies:* $Z \perp M(a) \mid A,U,X$; $Z \perp Y(a,m) \mid A, M(a), U, X$; $W \perp (A, Z) \mid M(a), U, X$; $W \perp M(a) \mid U, X$.
6. *Completeness.* (i) In arm $A=1$, for almost every stratum $(M,X)$, and (ii) in arm $A=0$, for almost every stratum $X$, use the conditional population law in that stratum. Under that law, for every measurable square-integrable $g(U)$, $E[g(U)\mid Z]=0$ almost surely implies $g(U)=0$ almost surely.

**Bridge functions.** The *outcome confounding bridge functions* $h_1(w, m, x)$ and $h_0(w, x)$ solve

$$E(Y \mid Z, A=1, M, X) = \int h_1(w, M, X)\, dF(w \mid Z, A=1, M, X),$$

$$E\{h_1(W, M, X) \mid Z, A=0, X\} = \int h_0(w, X)\, dF(w \mid Z, A=0, X).$$

Besides these consider *treatment confounding bridge functions* $q_0(z, x)$ and $q_1(z, m, x)$ solving

$$E\{q_0(Z, X) \mid W, A=0, X\} = \frac{1}{f(A = 0 \mid W, X)},$$

$$E\{q_1(Z, M, X) \mid W, A=1, M, X\}\, f(A=1 \mid W, M, X) = E\{q_0(Z, X) \mid W, A=0, M, X\}\, f(A=0 \mid W, M, X).$$

Under Assumptions 1–5, each of the representations

$$\psi = E\{\mathbf 1(A=0)\, q_0(Z,X)\, h_1(W,M,X)\} = E\{\mathbf 1(A=1)\, q_1(Z,M,X)\, Y\} = E\{h_0(W,X)\}$$

identifies $\psi = E[Y\{1,M(0)\}]$ under its own existence and completeness conditions, which differ:

- the first, when $h_1$ and $q_0$ exist, under the completeness condition 6(i) (given $Z, A = 1, M, X$) and the completeness condition stated as Assumption A.1.2 of the source's Supplementary Material;
- the second, when $q_0$ and $q_1$ exist, under Assumptions A.1.1–A.1.2 of the Supplementary Material, without Assumption 6;
- the third, when $h_1$ and $h_0$ exist, under Assumption 6 (both parts), as in the formula for a discrete mediator.

For any functions $h_1, h_0, q_0, q_1$ of these arguments put

$$\Phi = \mathbf 1(A=1)\, q_1(Z,M,X)\{Y - h_1(W,M,X)\} + \mathbf 1(A=0)\, q_0(Z,X)\{h_1(W,M,X) - h_0(W,X)\} + h_0(W,X) - \psi.$$

## Depends on

- [Proximal mediation formula for a discrete mediator](proximal-mediation-formula-2.md)

## Mean-zero calculation

Suppose that both functions of one of the three pairs solve their equations, that the conditions listed above for the corresponding representation hold (the third for $(h_1,h_0)$, the first for $(h_1,q_0)$, the second for $(q_0,q_1)$), and that every product in $\Phi$ is integrable. Then $E(\Phi) = 0$, whatever the other two functions are: with correct $(h_1,h_0)$ the first two terms
have conditional mean zero; with correct $q_0, h_1$ the first
term has conditional mean zero given $(Z,A,M,X)$ and the second recentres $h_0$; with correct
$q_0, q_1$ the weights reproduce the cross-world reweighting from $A = 0$ to $A = 1$ and the bridge terms telescope. (Dukes, Shpitser and Tchetgen
Tchetgen 2023, published edition: Theorem 2 with Equations 7–12 (not read; unverified).)

**Influence function and multiple robustness.** The mean-zero identity alone is not an influence-function or an asymptotic-normality theorem. In the regular semiparametric model of Dukes, Shpitser and Tchetgen Tchetgen (2023, published Theorem 3 and §3.2), suppose that Assumption 6 holds, the target is unique, outcome bridges exist throughout the model and treatment bridges exist at the true law. Under the regularity conditions for pathwise differentiation, with $\Phi$ square-integrable, $\Phi$ at the true bridges is an influence function for $\psi$. With unique bridges and the source’s surjectivity conditions at the true law, the efficiency bound is $E(\Phi^2)$: the maps $g\mapsto E[g(W,M,X)\mid Z,A=1,M,X]$ and $g\mapsto E[g(W,M,X)\mid Z,A=0,X]$ from $L_2(W,M,X)$ are onto their respective conditional $L_2$ spaces. The second domain also allows $M$. Surjectivity on the smaller domain of functions of $(W,X)$ would imply surjectivity on this domain, not conversely in general. For parametric bridges $h_j(\beta_j),q_j(\gamma_j)$ evaluated at the displayed arguments, write $P_n$ for the sample mean and take instruments $c_1(Z,M,X),c_0(Z,X),d_0(W,X)$ of dimensions matching $\beta_1,\beta_0,\gamma_0$, and $d_1=(1,W^{\mathsf T},M,X^{\mathsf T})^{\mathsf T}$ in the source’s numeric parametrisation. For numeric vectors and a scalar mediator, examples of $c_1,c_0,d_0$ respectively, when the dimensions match, are $(1,Z^{\mathsf T},M,X^{\mathsf T})^{\mathsf T}$, $(1,Z^{\mathsf T},X^{\mathsf T})^{\mathsf T}$ and $(1,W^{\mathsf T},X^{\mathsf T})^{\mathsf T}$. Fit the bridges by solving $P_n[A(Y-h_1)c_1]=0$, $P_n[(1-A)(\hat h_1-h_0)c_0]=0$, $P_n[((1-A)q_0-1)d_0]=0$ and $P_n[(Aq_1-(1-A)\hat q_0)d_1]=0$. The multiply robust estimate is $P_n[A\hat q_1(Y-\hat h_1)+(1-A)\hat q_0(\hat h_1-\hat h_0)+\hat h_0]$, where $\hat h_0=h_0(\hat\beta_0)$, not $h_0(\hat\gamma_0)$. The source reports consistency and asymptotic normality under regularity conditions for the estimating equations when any of $(h_1,h_0)$, $(h_1,q_0)$ or $(q_1,q_0)$ is correctly specified and the corresponding identification conditions hold; at the intersection, under the efficiency conditions above, the estimate attains the bound. The source does not enumerate all the estimation regularity conditions. The same correction of the parameter index applies to the source’s outcome-regression estimator. The multiply robust estimator is the proximal analogue of the triply robust mediation estimator of Tchetgen Tchetgen and Shpitser. The regular-model influence function and estimation results apply also to the dominated setting of a [general mediator](proximal-mediation-formula-2.md), under the same identification, differentiation and estimation conditions, with the stated instrument examples for numerical data. (Claims of the source, not read; unverified.)

## Remarks

**General mediator.** The three representations and the mean-zero calculation above hold also for a mediator with values in a standard Borel space, under the conditions for a [general mediator](proximal-mediation-formula-2.md) in place of the countability of $\mathcal S$ and of the positivity of $\Pr(M=m\mid A,U,X)$, if the treatment bridges also satisfy the latent equations of the next remark. (Derived here.)

**Latent equations of the treatment bridges.** Write $I_a=\mathbf 1(A=a)$, and let the treatment weights that are used be integrable on their arms. For the first two representations it suffices, in place of the completeness conditions of the Supplementary Material, that $E\{I_0\,q_0(Z,X)-1\mid U,X\}=0$, and for the second also that $E\{I_1\,q_1(Z,M,X)-I_0\,q_0(Z,X)\mid U,M,X\}=0$. This holds for a countable and for a general mediator. (Derived here.)

## Sources

- O. Dukes, I. Shpitser, and E. J. Tchetgen Tchetgen, "Proximal mediation analysis", Biometrika (2023), <https://doi.org/10.1093/biomet/asad015>; accepted version in the journal's format. Numbering of the published edition: Assumptions 1–7, Theorem 2 (alternative identification formulas, Equations 7–12, with Supplementary Assumptions A.1.1–A.1.2), Theorem 3 (influence function and efficiency bound), Section 3.2 and Theorem 5 (multiply robust estimation). The arXiv preprint (2109.11904) numbers these differently (not read; unverified).
